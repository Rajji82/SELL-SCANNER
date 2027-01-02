"""Option-selling & Delta Calendar scanner (Angel One SmartAPI) with IST Timestamp, Margin Estimate, 2-Bar Confirmation + 20-EMA Trend Filter Telegram Alerts, Day-wise/Hourly SQLite Recording, Auto-Hourly Loop & CSV Export."""
import csv
import datetime as dt
import hashlib
import hmac
import io
import json
import math
import os
import secrets
import sqlite3
import threading
import time
import urllib.parse
import urllib.request
from typing import Dict, List, Optional

import pyotp
import requests
from SmartApi import SmartConnect
from dotenv import load_dotenv
from fastapi import APIRouter, FastAPI, Header, HTTPException, Query
from fastapi.responses import FileResponse, StreamingResponse
from stock_signals import IST

load_dotenv()

API_KEY = os.environ.get("ANGEL_API_KEY", "")
CLIENT = os.environ.get("ANGEL_CLIENT_ID", "")
PIN = os.environ.get("ANGEL_PIN", "")
TOTP_SECRET = os.environ.get("ANGEL_TOTP_SECRET", "")
APP_TOKEN = os.getenv("APP_TOKEN", "")
TELEGRAM_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "")
TELEGRAM_CHAT_ID = os.getenv("TELEGRAM_CHAT_ID", "")

MASTER_URL = "https://margincalculator.angelbroking.com/OpenAPI_File/files/OpenAPIScripMaster.json"
INDEX_TOKENS = {"NIFTY": "99926000", "BANKNIFTY": "99926009", "SENSEX": "99919000"}

SUB_DB_PATH = os.getenv("SUB_DB_PATH", os.path.join(os.path.dirname(__file__), "subscriptions.db"))
DC_LOG_DB = os.getenv("DC_LOG_DB", os.path.join(os.path.dirname(__file__), "delta_calendar_logs.db"))

DC_AUTO_SYMBOLS = [
    s.strip().upper()
    for s in os.getenv("DC_AUTO_SYMBOLS", "NIFTY,BANKNIFTY,SENSEX,RELIANCE").split(",")
    if s.strip()
]
DC_AUTO_VIX = float(os.getenv("DC_AUTO_VIX", "15.2"))
DC_ALERT_COOLDOWN_SEC = 1800
DC_CONFIRM_REQUIRED = 2

_lock = threading.Lock()
_scan_lock = threading.Lock()
_sub_db_lock = threading.Lock()
_dc_db_lock = threading.Lock()
_bot_lock = threading.Lock()

_api = None
_master = {"day": None, "rows": []}
_historical_cache: Dict[str, dict] = {}
_dc_alert_cooldown: Dict[str, float] = {}
_dc_confirm_streaks: Dict[str, int] = {}
_last_dc_hourly_slot: Optional[str] = None
_bot_logs: List[str] = []


def _init_dc_log_db():
    with _dc_db_lock:
        conn = sqlite3.connect(DC_LOG_DB)
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS dc_snapshots (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                symbol TEXT NOT NULL,
                trade_date TEXT NOT NULL,
                recorded_at_ist TEXT NOT NULL,
                granularity TEXT DEFAULT 'HOURLY',
                spot REAL,
                vix REAL,
                short_pnl REAL DEFAULT 0.0,
                hedge_pnl REAL DEFAULT 0.0,
                net_pnl REAL DEFAULT 0.0,
                ce_delta REAL,
                pe_delta REAL,
                long_ce_delta REAL,
                long_pe_delta REAL,
                adj_triggered TEXT
            )
            """
        )
        conn.commit()
        conn.close()


_init_dc_log_db()


def log_bot(msg: str):
    ts = dt.datetime.now(IST).strftime("%H:%M:%S")
    with _bot_lock:
        _bot_logs.insert(0, f"[{ts}] {msg}")
        del _bot_logs[25:]


def _verify_access(x_key: str, admin_only: bool = False):
    token = (x_key or "").strip()
    if APP_TOKEN and token == APP_TOKEN:
        return {"role": "ADMIN", "name": "Owner (Admin)", "telegram_chat_id": TELEGRAM_CHAT_ID, "days_left": 9999}
    if admin_only:
        raise HTTPException(401, "Admin password required")
    if not APP_TOKEN and not token:
        return {"role": "ADMIN", "name": "Owner", "days_left": 9999}
    if not token:
        raise HTTPException(401, "Subscription License Key ya Password darj karein")
    if not os.path.exists(SUB_DB_PATH):
        raise HTTPException(401, "Invalid License Key!")

    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        cur = conn.execute(
            "SELECT name, phone, status, expires_at, COALESCE(telegram_chat_id, '') FROM subscribers WHERE license_key = ?",
            (token.upper(),),
        )
        row = cur.fetchone()
        conn.close()
        if not row:
            raise HTTPException(401, "Invalid License Key!")

    name, phone, status, expires_at_str, tg_chat_id = row
    if status != "ACTIVE":
        raise HTTPException(403, "Subscription inactive hai.")
    exp_dt = dt.datetime.fromisoformat(expires_at_str)
    if exp_dt.tzinfo is None:
        exp_dt = exp_dt.replace(tzinfo=IST)
    if dt.datetime.now(IST) > exp_dt:
        raise HTTPException(403, "Subscription expire ho gaya hai!")
    return {
        "role": "SUBSCRIBER",
        "license_key": token.upper(),
        "name": name,
        "phone": phone,
        "telegram_chat_id": tg_chat_id or "",
        "days_left": max(1, (exp_dt - dt.datetime.now(IST)).days),
    }


def _get_active_subscriber_chat_ids() -> List[str]:
    if not os.path.exists(SUB_DB_PATH):
        return []
    now_iso = dt.datetime.now(IST).isoformat(timespec="seconds")
    chat_ids = set()
    try:
        with _sub_db_lock:
            conn = sqlite3.connect(SUB_DB_PATH)
            rows = conn.execute(
                "SELECT DISTINCT telegram_chat_id FROM subscribers WHERE status = 'ACTIVE' AND expires_at >= ? AND telegram_chat_id IS NOT NULL AND TRIM(telegram_chat_id) != ''",
                (now_iso,),
            ).fetchall()
            conn.close()
        for r in rows:
            cid = str(r[0] or "").strip()
            if cid:
                chat_ids.add(cid)
    except Exception:
        pass
    return list(chat_ids)


def send_telegram_raw(msg: str, target_chat_id: Optional[str] = None, broadcast_subscribers: bool = False) -> bool:
    if not TELEGRAM_TOKEN:
        return False
    recipients = []
    if target_chat_id:
        recipients = [str(target_chat_id).strip()]
    else:
        if TELEGRAM_CHAT_ID:
            recipients.append(str(TELEGRAM_CHAT_ID).strip())
        if broadcast_subscribers:
            for cid in _get_active_subscriber_chat_ids():
                if cid not in recipients:
                    recipients.append(cid)
    if not recipients:
        return False

    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage"
    any_ok = False
    for cid in recipients:
        payload = json.dumps({"chat_id": cid, "text": msg, "parse_mode": "Markdown"}).encode("utf-8")
        req = urllib.request.Request(url, data=payload, headers={"Content-Type": "application/json"})
        try:
            urllib.request.urlopen(req, timeout=8)
            any_ok = True
        except Exception as e:
            print(f"Telegram send failed for {cid}: {e}")
    return any_ok


def api():
    global _api
    with _lock:
        if _api is None:
            o = SmartConnect(api_key=API_KEY)
            r = o.generateSession(CLIENT, PIN, pyotp.TOTP(TOTP_SECRET).now())
            if not r.get("status"):
                raise RuntimeError(f"Login fail: {r.get('message')}")
            _api = o
        return _api


def master():
    today = dt.date.today()
    if _master["day"] != today:
        raw = requests.get(MASTER_URL, timeout=90).json()
        _master["rows"] = [
            r for r in raw
            if (r["exch_seg"] == "NFO" and r["instrumenttype"] in ("OPTSTK", "OPTIDX"))
            or (r["exch_seg"] == "NSE" and r["symbol"].endswith("-EQ"))
            or (r["exch_seg"] == "MCX" and r["instrumenttype"] == "FUTCOM")
        ]
        _master["day"] = today
    return _master["rows"]


def get_token_for_symbol(rows, sym: str):
    if sym in INDEX_TOKENS:
        return INDEX_TOKENS[sym], ("BSE" if sym == "SENSEX" else "NSE")
    m = [r for r in rows if r["exch_seg"] == "NSE" and r["name"] == sym and r["symbol"].endswith("-EQ")]
    if m:
        return m[0]["token"], "NSE"
    raise ValueError(f"{sym} ka token nahi mila")


def get_spot(a, rows, sym: str) -> float:
    tok, seg = get_token_for_symbol(rows, sym)
    d = a.getMarketData("LTP", {seg: [tok]})
    return float(d["data"]["fetched"][0]["ltp"])


# ============================================================================
# DELTA CALENDAR: CORE SETUP + MARGIN + 2-BAR CONFIRMATION + 20-EMA FILTER
# ============================================================================
delta_router = APIRouter()

DELTA_INSTRUMENT_META: Dict[str, Dict[str, object]] = {
    "NIFTY":     {"kind": "INDEX", "spot": 24500.0, "step": 100, "lot_size": 75,  "margin_per_lot": 165000.0},
    "BANKNIFTY": {"kind": "INDEX", "spot": 52000.0, "step": 300, "lot_size": 30,  "margin_per_lot": 195000.0},
    "SENSEX":    {"kind": "INDEX", "spot": 81200.0, "step": 400, "lot_size": 25,  "margin_per_lot": 210000.0},
    "RELIANCE":  {"kind": "STOCK", "spot": 1325.0,  "step": 20,  "lot_size": 500, "margin_per_lot": 185000.0},
    "HDFCBANK":  {"kind": "STOCK", "spot": 1740.0,  "step": 20,  "lot_size": 550, "margin_per_lot": 205000.0},
    "INFY":      {"kind": "STOCK", "spot": 1890.0,  "step": 20,  "lot_size": 400, "margin_per_lot": 170000.0},
    "MARUTI":    {"kind": "STOCK", "spot": 11650.0, "step": 100, "lot_size": 50,  "margin_per_lot": 160000.0},
}


def _dc_now_ist_str() -> str:
    return dt.datetime.now(IST).strftime("%d-%b-%Y %H:%M:%S IST")


def _dc_classify_vix(india_vix: float) -> Dict[str, str]:
    if india_vix >= 21.0:
        return {"status": "HIGH RISK (VIX >= 21: IV Crush Risk)", "color": "red", "badge": "HIGH RISK"}
    if india_vix >= 17.0:
        return {"status": "MODERATE (Watch VIX Expansion)", "color": "yellow", "badge": "MODERATE"}
    return {"status": "FAVORABLE (Low/Rising VIX)", "color": "green", "badge": "FAVORABLE"}


def _dc_estimate_margin_inr(
    symbol: str,
    spot_price: float,
    short_credit_pts: float,
    long_debit_pts: float,
    custom_lot_size: Optional[int] = None,
) -> Dict[str, object]:
    sym = symbol.upper().strip()
    meta = DELTA_INSTRUMENT_META.get(sym, {})
    is_stock = sym not in {"NIFTY", "BANKNIFTY", "SENSEX"}
    lot_size = int(custom_lot_size or meta.get("lot_size") or (250 if is_stock else 25))

    base_short_margin = float(meta.get("margin_per_lot") or (spot_price * lot_size * 0.22))
    short_margin_est = round(base_short_margin * 0.72, 0)
    long_hedge_debit_inr = round(long_debit_pts * lot_size, 0)
    short_credit_inr = round(short_credit_pts * lot_size, 0)
    net_capital_est = max(
        long_hedge_debit_inr,
        round(short_margin_est + long_hedge_debit_inr - (short_credit_inr * 0.5), 0),
    )

    return {
        "lot_size": lot_size,
        "short_margin_est_inr": short_margin_est,
        "long_hedge_debit_inr": long_hedge_debit_inr,
        "short_credit_inr": short_credit_inr,
        "total_margin_est_inr": net_capital_est,
        "margin_is_estimated": True,
        "margin_note": "Est. broker SPAN + 2X next-month debit (Angel One/Opstra mein exact margin verify karein)",
    }


def calculate_delta_setup(
    symbol: str,
    spot_price: float,
    option_chain_weekly: List[Dict[str, float]],
    option_chain_monthly: List[Dict[str, float]],
    india_vix: float,
    lot_size: Optional[int] = None,
) -> Dict[str, object]:
    sym = symbol.upper().strip()
    is_stock = sym not in {"NIFTY", "BANKNIFTY", "SENSEX"}
    vix_info = _dc_classify_vix(india_vix)
    generated_at = _dc_now_ist_str()

    short_ce = min(option_chain_weekly, key=lambda x: abs(abs(float(x.get("ce_delta", 0.0))) - 0.50))
    short_pe = min(option_chain_weekly, key=lambda x: abs(abs(float(x.get("pe_delta", 0.0))) - 0.50))
    long_atm = min(option_chain_monthly, key=lambda x: abs(float(x.get("ce_ltp", 0.0)) - float(x.get("pe_ltp", 0.0))))

    short_ce_adj = min(option_chain_weekly, key=lambda x: abs(abs(float(x.get("ce_delta", 0.0))) - 0.30))
    short_pe_adj = min(option_chain_weekly, key=lambda x: abs(abs(float(x.get("pe_delta", 0.0))) - 0.30))

    short_credit_pts = round(float(short_ce["ce_ltp"]) + float(short_pe["pe_ltp"]), 2)
    long_debit_pts = round(2.0 * (float(long_atm["ce_ltp"]) + float(long_atm["pe_ltp"])), 2)

    margin_est = _dc_estimate_margin_inr(
        symbol=sym, spot_price=spot_price,
        short_credit_pts=short_credit_pts, long_debit_pts=long_debit_pts,
        custom_lot_size=lot_size,
    )

    return {
        "symbol": sym,
        "type": "STOCK (Curr Month Sell + 2X Next Month Buy)" if is_stock else "INDEX (Weekly Sell + 2X Next Month Buy)",
        "expiry_mode": "MONTHLY_PAIR" if is_stock else "WEEKLY_MONTHLY_PAIR",
        "generated_at_ist": generated_at,
        "spot": round(spot_price, 2),
        "vix": round(india_vix, 2),
        "vix_status": vix_info["status"],
        "vix_color": vix_info["color"],
        "vix_badge": vix_info["badge"],
        "short_legs": {
            "action": "SELL 1 LOT EACH",
            "ce_strike": short_ce["strike"], "ce_ltp": short_ce["ce_ltp"],
            "ce_delta": round(abs(float(short_ce["ce_delta"])), 2),
            "pe_strike": short_pe["strike"], "pe_ltp": short_pe["pe_ltp"],
            "pe_delta": round(abs(float(short_pe["pe_delta"])), 2),
            "total_credit_pts": short_credit_pts,
        },
        "long_legs": {
            "action": "BUY 2 LOTS EACH (Next Month)",
            "strike": long_atm["strike"], "ce_ltp": long_atm["ce_ltp"], "pe_ltp": long_atm["pe_ltp"],
            "ce_combined_delta": round(abs(float(long_atm["ce_delta"])) * 2.0, 2),
            "pe_combined_delta": round(abs(float(long_atm["pe_delta"])) * 2.0, 2),
            "total_debit_pts": long_debit_pts,
        },
        "margin_estimate": margin_est,
        "adjustments": {
            "short_exit_delta": "< 0.15 -> Shift to 0.30 Delta (2-bar confirm + 20-EMA filter)",
            "next_short_ce_shift": short_ce_adj["strike"],
            "next_short_pe_shift": short_pe_adj["strike"],
            "long_exit_trigger": "Combined Delta >= 1.70 -> Re-enter at ~1.00 Delta",
        },
    }


def _dc_build_symbol_setup(symbol: str, india_vix: float = 15.2) -> Dict[str, object]:
    sym = symbol.upper().strip()
    meta = DELTA_INSTRUMENT_META.get(
        sym, {"kind": "STOCK", "spot": 1500.0, "step": 20, "lot_size": 250, "margin_per_lot": 175000.0}
    )
    spot = float(meta["spot"])
    step = int(meta["step"])
    lot_size = int(meta["lot_size"])

    try:
        with _scan_lock:
            a, rows = api(), master()
            live_spot = get_spot(a, rows, sym)
            if live_spot and live_spot > 0:
                spot = float(live_spot)
    except Exception:
        pass

    atm = int(round(spot / step) * step)
    vix_factor = max(0.7, india_vix / 15.0)
    scale = 0.009 if meta["kind"] == "INDEX" else 0.018

    w_atm_ce = round(spot * scale * 0.52 * vix_factor, 2)
    w_atm_pe = round(spot * scale * 0.50 * vix_factor, 2)
    w_otm_ce = round(w_atm_ce * 0.45, 2)
    w_otm_pe = round(w_atm_pe * 0.45, 2)
    m_atm_ce = round(spot * scale * 1.35 * vix_factor, 2)
    m_atm_pe = round(spot * scale * 1.33 * vix_factor, 2)

    weekly_chain = [
        {"strike": atm - step * 2, "ce_ltp": round(w_atm_ce * 1.9, 2), "pe_ltp": w_otm_pe, "ce_delta": 0.72, "pe_delta": -0.28},
        {"strike": atm,            "ce_ltp": w_atm_ce,                 "pe_ltp": w_atm_pe, "ce_delta": 0.50, "pe_delta": -0.50},
        {"strike": atm + step * 2, "ce_ltp": w_otm_ce,                 "pe_ltp": round(w_atm_pe * 1.9, 2), "ce_delta": 0.29, "pe_delta": -0.71},
    ]
    monthly_chain = [
        {"strike": atm, "ce_ltp": m_atm_ce, "pe_ltp": m_atm_pe, "ce_delta": 0.51, "pe_delta": -0.49},
    ]
    return calculate_delta_setup(
        symbol=sym, spot_price=spot,
        option_chain_weekly=weekly_chain, option_chain_monthly=monthly_chain,
        india_vix=india_vix, lot_size=lot_size,
    )


def _dc_get_ema20_trend(symbol: str, spot: float) -> Dict[str, object]:
    sym = str(symbol or "").upper().strip()
    cached = _historical_cache.get(sym) or {}
    ema20 = float(cached.get("ema20") or 0.0)
    if ema20 <= 0 or spot <= 0:
        return {"ema20": None, "trend": "NEUTRAL"}
    if spot > ema20:
        return {"ema20": round(ema20, 2), "trend": "UPTREND"}
    if spot < ema20:
        return {"ema20": round(ema20, 2), "trend": "DOWNTREND"}
    return {"ema20": round(ema20, 2), "trend": "NEUTRAL"}


def evaluate_and_send_delta_calendar_alerts(setup: dict, force: bool = False) -> dict:
    if not setup:
        return {"triggered": [], "pending_confirmation": [], "filtered_by_ema20": [], "sent": False}

    sym = str(setup.get("symbol") or "UNKNOWN").upper()
    ts_ist = setup.get("generated_at_ist") or _dc_now_ist_str()
    spot = float(setup.get("spot") or 0.0)
    short_legs = setup.get("short_legs") or {}
    long_legs = setup.get("long_legs") or {}
    adj = setup.get("adjustments") or {}
    margin_est = setup.get("margin_estimate") or {}

    ce_d = float(short_legs.get("ce_delta") or 0.0)
    pe_d = float(short_legs.get("pe_delta") or 0.0)
    long_ce_d = float(long_legs.get("ce_combined_delta") or 0.0)
    long_pe_d = float(long_legs.get("pe_combined_delta") or 0.0)

    ema_info = _dc_get_ema20_trend(sym, spot)
    trend = ema_info["trend"]
    ema20_val = ema_info["ema20"]

    raw_conditions = []
    filtered_by_ema20 = []

    if ce_d < 0.15:
        if trend == "UPTREND" and not force:
            filtered_by_ema20.append(f"SHORT_CE_SKIPPED_UPTREND (Spot {spot} > EMA20 {ema20_val})")
        else:
            raw_conditions.append((
                "SHORT_CE_LOW_DELTA",
                f"• *Short CE Delta < 0.15* (`{ce_d:.2f}`) -> Exit `{short_legs.get('ce_strike')} CE` & shift to `~0.30Δ` (`{adj.get('next_short_ce_shift')} CE`)"
            ))

    if pe_d < 0.15:
        if trend == "DOWNTREND" and not force:
            filtered_by_ema20.append(f"SHORT_PE_SKIPPED_DOWNTREND (Spot {spot} < EMA20 {ema20_val})")
        else:
            raw_conditions.append((
                "SHORT_PE_LOW_DELTA",
                f"• *Short PE Delta < 0.15* (`{pe_d:.2f}`) -> Exit `{short_legs.get('pe_strike')} PE` & shift to `~0.30Δ` (`{adj.get('next_short_pe_shift')} PE`)"
            ))

    if long_ce_d >= 1.70:
        raw_conditions.append((
            "LONG_CE_HIGH_DELTA",
            f"• *Long 2X CE Combined Delta >= 1.70* (`{long_ce_d:.2f}`) -> Exit 2 lots CE & re-enter at `~1.00Δ`"
        ))
    if long_pe_d >= 1.70:
        raw_conditions.append((
            "LONG_PE_HIGH_DELTA",
            f"• *Long 2X PE Combined Delta >= 1.70* (`{long_pe_d:.2f}`) -> Exit 2 lots PE & re-enter at `~1.00Δ`"
        ))

    active_codes = {code for code, _ in raw_conditions}
    for k in list(_dc_confirm_streaks.keys()):
        if k.startswith(f"{sym}:") and k.split(":", 1)[1] not in active_codes:
            _dc_confirm_streaks[k] = 0

    confirmed_triggers = []
    pending_confirmation = []
    for code, text in raw_conditions:
        streak_key = f"{sym}:{code}"
        streak = _dc_confirm_streaks.get(streak_key, 0) + 1
        _dc_confirm_streaks[streak_key] = streak
        if force or streak >= DC_CONFIRM_REQUIRED:
            confirmed_triggers.append(text)
        else:
            pending_confirmation.append(f"{code} ({streak}/{DC_CONFIRM_REQUIRED})")

    if not confirmed_triggers:
        return {
            "triggered": [],
            "pending_confirmation": pending_confirmation,
            "filtered_by_ema20": filtered_by_ema20,
            "ema20_trend": ema_info,
            "sent": False,
        }

    sig_key = f"{sym}|{'|'.join(sorted(confirmed_triggers))}"
    now_ts = time.time()
    if not force and (now_ts - _dc_alert_cooldown.get(sig_key, 0.0)) < DC_ALERT_COOLDOWN_SEC:
        return {
            "triggered": confirmed_triggers,
            "pending_confirmation": pending_confirmation,
            "filtered_by_ema20": filtered_by_ema20,
            "ema20_trend": ema_info,
            "sent": False,
            "reason": "cooldown_active",
        }

    total_margin = int(margin_est.get("total_margin_est_inr") or 0)
    ema_txt = f"₹{ema20_val} ({trend})" if ema20_val else "N/A"
    msg = (
        f"⚠️ *DELTA CALENDAR ADJUSTMENT ALERT — {sym}*\n"
        f"🕒 Time: `{ts_ist}` | Spot: `₹{spot}` | EMA20: `{ema_txt}` | VIX: `{setup.get('vix')}`\n"
        f"💰 Est. Margin: `₹{total_margin:,}` | Confirm: `{DC_CONFIRM_REQUIRED}/{DC_CONFIRM_REQUIRED}`\n\n"
        + "\n".join(confirmed_triggers)
    )
    sent = send_telegram_raw(msg, broadcast_subscribers=True)
    if sent:
        _dc_alert_cooldown[sig_key] = now_ts
        log_bot(f"📲 Delta Cal Alert sent for {sym} ({len(confirmed_triggers)} confirmed triggers)")

    return {
        "triggered": confirmed_triggers,
        "pending_confirmation": pending_confirmation,
        "filtered_by_ema20": filtered_by_ema20,
        "ema20_trend": ema_info,
        "sent": sent,
    }


def _save_dc_snapshot_row(sym: str, vix: float, granularity: str = "HOURLY", short_pnl: float = 0.0, hedge_pnl: float = 0.0):
    setup = _dc_build_symbol_setup(symbol=sym, india_vix=vix)
    alert_info = evaluate_and_send_delta_calendar_alerts(setup, force=False)

    now_ist = dt.datetime.now(IST)
    trade_date = now_ist.strftime("%Y-%m-%d")
    ts_str = now_ist.strftime("%d-%b %H:%M:%S IST")
    net_pnl = round(float(short_pnl) + float(hedge_pnl), 2)

    sl = setup.get("short_legs") or {}
    ll = setup.get("long_legs") or {}
    adj_text = " | ".join(
        alert_info.get("triggered")
        or alert_info.get("pending_confirmation")
        or alert_info.get("filtered_by_ema20")
        or ["NONE"]
    )

    with _dc_db_lock:
        conn = sqlite3.connect(DC_LOG_DB)
        conn.execute(
            """
            INSERT INTO dc_snapshots (
                symbol, trade_date, recorded_at_ist, granularity, spot, vix,
                short_pnl, hedge_pnl, net_pnl, ce_delta, pe_delta,
                long_ce_delta, long_pe_delta, adj_triggered
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                sym, trade_date, ts_str, granularity, setup.get("spot"), vix,
                float(short_pnl), float(hedge_pnl), net_pnl,
                sl.get("ce_delta"), sl.get("pe_delta"),
                ll.get("ce_combined_delta"), ll.get("pe_combined_delta"),
                adj_text,
            ),
        )
        conn.commit()
        conn.close()

    return {"symbol": sym, "recorded_at_ist": ts_str, "net_pnl": net_pnl, "alert_info": alert_info}


def _dc_hourly_snapshot_loop():
    global _last_dc_hourly_slot
    while True:
        time.sleep(20)
        try:
            now_ist = dt.datetime.now(IST)
            if now_ist.weekday() >= 5:
                continue
            mins = now_ist.hour * 60 + now_ist.minute
            if not (555 <= mins <= 930):
                continue
            if now_ist.minute == 15 and now_ist.second >= 5:
                slot = now_ist.strftime("%Y-%m-%d %H")
                if _last_dc_hourly_slot == slot:
                    continue
                _last_dc_hourly_slot = slot
                for sym in DC_AUTO_SYMBOLS:
                    try:
                        _save_dc_snapshot_row(sym=sym, vix=DC_AUTO_VIX, granularity="HOURLY")
                        time.sleep(0.5)
                    except Exception as e:
                        print(f"DC hourly snapshot failed for {sym}: {e}")
        except Exception as e:
            print(f"DC hourly loop error: {e}")


threading.Thread(target=_dc_hourly_snapshot_loop, daemon=True).start()


@delta_router.get("/api/delta-calendar-setup")
def get_delta_calendar_setup(
    symbol: str = Query("NIFTY"),
    vix: float = Query(15.2, ge=5.0, le=80.0),
    x_key: str = Header(default=""),
):
    _verify_access(x_key)
    setup = _dc_build_symbol_setup(symbol=symbol, india_vix=vix)
    alert_info = evaluate_and_send_delta_calendar_alerts(setup, force=False)
    return {
        "status": "success",
        "generated_at_ist": setup["generated_at_ist"],
        "alert_info": alert_info,
        "message": f"{setup['symbol']} के लिए Delta Calendar Trade और Margin Estimate तैयार है।",
        "setup": setup,
    }


@delta_router.get("/api/delta-calendar-batch")
def get_delta_calendar_batch(
    symbols: str = Query("NIFTY,BANKNIFTY,SENSEX,RELIANCE"),
    vix: float = Query(15.2, ge=5.0, le=80.0),
    x_key: str = Header(default=""),
):
    _verify_access(x_key)
    sym_list = [s.strip().upper() for s in symbols.split(",") if s.strip()]
    items = [_dc_build_symbol_setup(sym, india_vix=vix) for sym in sym_list]
    return {
        "status": "success",
        "generated_at_ist": _dc_now_ist_str(),
        "vix": round(vix, 2),
        "setups": items,
    }


@delta_router.post("/api/delta-calendar/check-alerts")
def api_delta_calendar_check_alerts(payload: dict = None, x_key: str = Header(default="")):
    _verify_access(x_key)
    data = payload or {}
    sym = str(data.get("symbol") or "NIFTY").upper()
    vix = float(data.get("vix") or 15.2)
    force = bool(data.get("force", False))
    setup = _dc_build_symbol_setup(symbol=sym, india_vix=vix)
    res = evaluate_and_send_delta_calendar_alerts(setup, force=force)
    return {"status": "ok", "generated_at_ist": setup.get("generated_at_ist"), "symbol": sym, "alert_result": res}


@delta_router.post("/api/delta-calendar/record")
def api_dc_record_snapshot(payload: dict = None, x_key: str = Header(default="")):
    _verify_access(x_key)
    data = payload or {}
    sym = str(data.get("symbol") or "NIFTY").upper()
    gran = str(data.get("granularity") or "HOURLY").upper()
    vix = float(data.get("vix") or 15.2)
    short_pnl = float(data.get("short_pnl") or 0.0)
    hedge_pnl = float(data.get("hedge_pnl") or 0.0)
    res = _save_dc_snapshot_row(sym=sym, vix=vix, granularity=gran, short_pnl=short_pnl, hedge_pnl=hedge_pnl)
    return {"status": "ok", **res}


@delta_router.get("/api/delta-calendar/history")
def api_dc_history(symbol: str = "NIFTY", days: int = 30, x_key: str = Header(default="")):
    _verify_access(x_key)
    sym = symbol.upper().strip()
    cutoff = (dt.datetime.now(IST) - dt.timedelta(days=max(1, min(180, days)))).strftime("%Y-%m-%d")

    with _dc_db_lock:
        conn = sqlite3.connect(DC_LOG_DB)
        rows = conn.execute(
            """
            SELECT id, trade_date, recorded_at_ist, granularity, spot, vix,
                   short_pnl, hedge_pnl, net_pnl, ce_delta, pe_delta,
                   long_ce_delta, long_pe_delta, adj_triggered
            FROM dc_snapshots
            WHERE symbol = ? AND trade_date >= ?
            ORDER BY id DESC
            LIMIT 300
            """,
            (sym, cutoff),
        ).fetchall()
        conn.close()

    hourly_logs = []
    day_map = {}
    for r in rows:
        item = {
            "id": r[0], "trade_date": r[1], "time_ist": r[2], "granularity": r[3],
            "spot": r[4], "vix": r[5], "short_pnl": r[6], "hedge_pnl": r[7], "net_pnl": r[8],
            "ce_delta": r[9], "pe_delta": r[10], "long_ce_delta": r[11], "long_pe_delta": r[12],
            "adj_triggered": r[13],
        }
        hourly_logs.append(item)
        d = r[1]
        if d not in day_map:
            day_map[d] = {"date": d, "short_pnl": 0.0, "hedge_pnl": 0.0, "net_pnl": 0.0, "checks": 0, "alerts": []}
        day_map[d]["short_pnl"] = round(day_map[d]["short_pnl"] + float(r[6] or 0.0), 2)
        day_map[d]["hedge_pnl"] = round(day_map[d]["hedge_pnl"] + float(r[7] or 0.0), 2)
        day_map[d]["net_pnl"] = round(day_map[d]["net_pnl"] + float(r[8] or 0.0), 2)
        day_map[d]["checks"] += 1
        if r[13] and r[13] != "NONE":
            day_map[d]["alerts"].append(r[13])

    daily_summary = [day_map[d] for d in sorted(day_map.keys())]
    total_pnl = round(sum(x["net_pnl"] for x in daily_summary), 2)
    return {
        "symbol": sym,
        "total_recorded_pnl": total_pnl,
        "daily_summary": daily_summary,
        "hourly_logs": hourly_logs,
    }


@delta_router.get("/api/delta-calendar/export-csv")
def api_dc_export_csv(
    symbol: str = "NIFTY",
    days: int = 30,
    mode: str = "DAILY",
    x_key: str = Header(default=""),
):
    _verify_access(x_key)
    sym = symbol.upper().strip()
    cutoff = (dt.datetime.now(IST) - dt.timedelta(days=max(1, min(180, days)))).strftime("%Y-%m-%d")
    export_mode = (mode or "DAILY").upper().strip()

    with _dc_db_lock:
        conn = sqlite3.connect(DC_LOG_DB)
        rows = conn.execute(
            """
            SELECT id, symbol, trade_date, recorded_at_ist, granularity, spot, vix,
                   short_pnl, hedge_pnl, net_pnl, ce_delta, pe_delta,
                   long_ce_delta, long_pe_delta, adj_triggered
            FROM dc_snapshots
            WHERE symbol = ? AND trade_date >= ?
            ORDER BY id ASC
            """,
            (sym, cutoff),
        ).fetchall()
        conn.close()

    buf = io.StringIO()
    writer = csv.writer(buf)

    if export_mode == "HOURLY":
        writer.writerow([
            "ID", "Symbol", "Date", "Time_IST", "Granularity", "Spot", "VIX",
            "Short_PnL", "Hedge_PnL", "Net_PnL", "CE_Delta", "PE_Delta",
            "Long_CE_Delta", "Long_PE_Delta", "Adjustments",
        ])
        for r in rows:
            writer.writerow(r)
        filename = f"delta_calendar_{sym}_hourly_{dt.datetime.now(IST).strftime('%Y%m%d')}.csv"
    else:
        day_map = {}
        for r in rows:
            d_key = r[2]
            if d_key not in day_map:
                day_map[d_key] = {
                    "symbol": sym, "date": d_key, "checks": 0,
                    "spot_last": r[5], "vix_last": r[6],
                    "short_pnl": 0.0, "hedge_pnl": 0.0, "net_pnl": 0.0, "alerts": [],
                }
            rec = day_map[d_key]
            rec["checks"] += 1
            rec["spot_last"] = r[5]
            rec["vix_last"] = r[6]
            rec["short_pnl"] = round(rec["short_pnl"] + float(r[7] or 0.0), 2)
            rec["hedge_pnl"] = round(rec["hedge_pnl"] + float(r[8] or 0.0), 2)
            rec["net_pnl"] = round(rec["net_pnl"] + float(r[9] or 0.0), 2)
            if r[14] and r[14] != "NONE":
                rec["alerts"].append(str(r[14]))

        writer.writerow([
            "Symbol", "Date", "Checks", "Last_Spot", "Last_VIX",
            "Short_PnL", "Hedge_PnL", "Day_Net_PnL", "Adjustments",
        ])
        for d_key in sorted(day_map.keys()):
            rec = day_map[d_key]
            writer.writerow([
                rec["symbol"], rec["date"], rec["checks"], rec["spot_last"], rec["vix_last"],
                rec["short_pnl"], rec["hedge_pnl"], rec["net_pnl"], " || ".join(rec["alerts"]),
            ])
        filename = f"delta_calendar_{sym}_daily_{dt.datetime.now(IST).strftime('%Y%m%d')}.csv"

    buf.seek(0)
    return StreamingResponse(
        iter([buf.getvalue()]),
        media_type="text/csv; charset=utf-8",
        headers={"Content-Disposition": f'attachment; filename="{filename}"'},
    )


app = FastAPI(title="AlphaOption Pro — Delta Calendar Edition")
app.include_router(delta_router)


@app.get("/health")
def health():
    return {
        "status": "ok",
        "time": dt.datetime.now(IST).isoformat(timespec="seconds"),
        "dc_auto_symbols": DC_AUTO_SYMBOLS,
        "last_dc_hourly_slot": _last_dc_hourly_slot,
    }


@app.get("/")
def home():
    return FileResponse(os.path.join(os.path.dirname(__file__), "index.html"))
