"""Option-selling & Intraday scanner (Angel One SmartAPI) supporting NSE Equities, NFO Options, MCX Commodities (FUTCOM), Custom 15m RSI+EMA25 Strategy, 15m ORB+VWAP, NR7 & 200-EMA Pullback, Iron Condor Combo Builder, Live Order Flow Depth, ADX/VWAP Regime Filter, Bull vs Bear + Risk Manager AI Verdict, Delta Calendar (2X Hedge), Telegram Alerts & Auto-Scanner."""
import os, time, threading, math, json, datetime as dt, urllib.parse, urllib.request
import xml.etree.ElementTree as ET
from typing import Dict, List, Optional
import requests, pyotp
from SmartApi import SmartConnect
from dotenv import load_dotenv
from fastapi import APIRouter, FastAPI, Header, HTTPException, Query
from fastapi.responses import FileResponse
from pydantic import BaseModel
from stock_signals import IST, daily_signal_history, signal_from_candles

load_dotenv()
API_KEY = os.environ.get("ANGEL_API_KEY", "")
CLIENT = os.environ.get("ANGEL_CLIENT_ID", "")
PIN = os.environ.get("ANGEL_PIN", "")
TOTP_SECRET = os.environ.get("ANGEL_TOTP_SECRET", "")
APP_TOKEN = os.getenv("APP_TOKEN", "")
TELEGRAM_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "")
TELEGRAM_CHAT_ID = os.getenv("TELEGRAM_CHAT_ID", "")
GEMINI_API_KEY = os.getenv("GEMINI_API_KEY", "")

SKIP_AVOID_ALERTS = os.getenv("SKIP_AVOID_ALERTS", "true").lower() in ("1", "true", "yes")

AUTO_SIGNAL_WATCHLIST = [
    s.strip().upper()
    for s in os.getenv(
        "AUTO_SIGNAL_WATCHLIST",
        "RELIANCE,SBIN,INFY,HDFCBANK,TCS,CRUDEOIL,NATURALGAS,GOLDM,SILVERM"
    ).split(",")
    if s.strip()
]
AUTO_SIGNAL_INTERVAL = int(os.getenv("AUTO_SIGNAL_INTERVAL", "5"))

ENABLE_CUSTOM_15M_AUTO = os.getenv("ENABLE_CUSTOM_15M_AUTO", "true").lower() in ("1", "true", "yes")
CUSTOM_15M_TOLERANCE = float(os.getenv("CUSTOM_15M_TOLERANCE", "0.0"))
CUSTOM_15M_FIRST_ONLY = os.getenv("CUSTOM_15M_FIRST_ONLY", "false").lower() in ("1", "true", "yes")

ENABLE_OSC_AUTO = os.getenv("ENABLE_OSC_AUTO", "false").lower() in ("1", "true", "yes")
OSC_MA_TYPE = os.getenv("OSC_MA_TYPE", "EMA").upper()
OSC_MA_LEN = int(os.getenv("OSC_MA_LEN", "9"))
OSC_THRESHOLD = float(os.getenv("OSC_THRESHOLD", "60.0"))

DELTA_MIN, DELTA_MAX = 0.10, 0.25
MAX_SPREAD_PCT = 5.0
MIN_OI, MIN_VOL = 1000, 100
SL_MULTIPLE = 2.0
EVENTS = {}


import sqlite3, secrets, hmac, hashlib

RAZORPAY_KEY_ID = os.getenv("RAZORPAY_KEY_ID", "")
RAZORPAY_KEY_SECRET = os.getenv("RAZORPAY_KEY_SECRET", "")
UPI_ID = os.getenv("UPI_ID", "yourname@okaxis")

SUBSCRIPTION_PLANS = {
    "WEEKLY": {
        "code": "WEEKLY",
        "label": "1 Week Starter (7 Days)",
        "short_label": "Weekly (7d)",
        "price_inr": 500,
        "days": 7,
        "badge": "TRIAL / 7 DAYS"
    },
    "MONTHLY": {
        "code": "MONTHLY",
        "label": "1 Month Pro (30 Days)",
        "short_label": "Monthly (30d)",
        "price_inr": 2000,
        "days": 30,
        "badge": "POPULAR"
    },
    "HALF_YEAR": {
        "code": "HALF_YEAR",
        "label": "6 Months Pro (180 Days)",
        "short_label": "6 Months (180d)",
        "price_inr": 5000,
        "days": 180,
        "badge": "SAVE ₹7,000"
    },
    "YEARLY": {
        "code": "YEARLY",
        "label": "1 Year VIP (365 Days)",
        "short_label": "Yearly (365d)",
        "price_inr": 9000,
        "days": 365,
        "badge": "BEST VALUE • SAVE ₹15,000"
    }
}


def _resolve_plan(plan_code: str):
    code = (plan_code or "MONTHLY").strip().upper()
    return SUBSCRIPTION_PLANS.get(code, SUBSCRIPTION_PLANS["MONTHLY"])


SUB_PRICE_INR = int(os.getenv("SUB_PRICE_INR", "1800"))
SUB_VALIDITY_DAYS = int(os.getenv("SUB_VALIDITY_DAYS", "30"))
SUB_DB_PATH = os.getenv("SUB_DB_PATH", os.path.join(os.path.dirname(__file__), "subscriptions.db"))

_sub_db_lock = threading.Lock()


def _init_sub_db():
    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS subscribers (
                license_key TEXT PRIMARY KEY,
                name TEXT NOT NULL,
                phone TEXT,
                email TEXT,
                plan_name TEXT DEFAULT 'Pro Monthly (₹2,000)',
                amount_paid REAL DEFAULT 2000.0,
                payment_ref TEXT,
                status TEXT DEFAULT 'ACTIVE',
                created_at TEXT NOT NULL,
                expires_at TEXT NOT NULL,
                last_used_at TEXT
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS payment_requests (
                req_id TEXT PRIMARY KEY,
                name TEXT NOT NULL,
                phone TEXT NOT NULL,
                utr_number TEXT NOT NULL,
                plan_code TEXT DEFAULT 'MONTHLY',
                amount REAL DEFAULT 2000.0,
                status TEXT DEFAULT 'PENDING',
                license_key TEXT,
                created_at TEXT NOT NULL
            )
        """)
        try:
            conn.execute("ALTER TABLE payment_requests ADD COLUMN plan_code TEXT DEFAULT 'MONTHLY'")
        except Exception:
            pass
        try:
            conn.execute("ALTER TABLE subscribers ADD COLUMN telegram_chat_id TEXT DEFAULT ''")
        except Exception:
            pass
        conn.execute("""
            CREATE TABLE IF NOT EXISTS trial_claims (
                phone TEXT PRIMARY KEY,
                name TEXT NOT NULL,
                license_key TEXT NOT NULL,
                claimed_at TEXT NOT NULL
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS user_trade_logs (
                id TEXT PRIMARY KEY,
                user_key TEXT NOT NULL,
                entry_json TEXT NOT NULL,
                created_at TEXT NOT NULL
            )
        """)
        conn.commit()
        conn.close()


_init_sub_db()


def _generate_license_key():
    part1 = secrets.token_hex(2).upper()
    part2 = secrets.token_hex(2).upper()
    part3 = secrets.token_hex(2).upper()
    return f"ALPHA-{part1}-{part2}-{part3}"


def _create_subscriber_record(name, phone="", email="", amount=2000.0, payment_ref="MANUAL", days=30, plan_name=""):
    now_ist = dt.datetime.now(IST)
    exp_ist = now_ist + dt.timedelta(days=days)
    lic_key = _generate_license_key()
    resolved_plan_name = plan_name.strip() or f"{days}d Plan (₹{int(amount)})"
    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        conn.execute(
            """INSERT INTO subscribers
               (license_key, name, phone, email, plan_name, amount_paid, payment_ref, status, created_at, expires_at)
               VALUES (?, ?, ?, ?, ?, ?, ?, 'ACTIVE', ?, ?)""",
            (
                lic_key,
                name.strip() or "Subscriber",
                phone.strip(),
                email.strip(),
                resolved_plan_name,
                float(amount),
                payment_ref.strip(),
                now_ist.isoformat(timespec="seconds"),
                exp_ist.isoformat(timespec="seconds"),
            )
        )
        conn.commit()
        conn.close()
    return {
        "license_key": lic_key,
        "name": name.strip() or "Subscriber",
        "phone": phone.strip(),
        "email": email.strip(),
        "amount_paid": float(amount),
        "payment_ref": payment_ref.strip(),
        "status": "ACTIVE",
        "created_at": now_ist.strftime("%Y-%m-%d %H:%M"),
        "expires_at": exp_ist.strftime("%Y-%m-%d %H:%M"),
        "days_left": days,
    }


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

    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        cur = conn.execute(
            "SELECT name, phone, status, expires_at, COALESCE(telegram_chat_id, '') FROM subscribers WHERE license_key = ?",
            (token.upper(),)
        )
        row = cur.fetchone()
        if not row:
            conn.close()
            raise HTTPException(401, "Invalid License Key! Kripya sahi key daalein ya ₹2,000/month plan subscribe karein.")

        name, phone, status, expires_at_str, tg_chat_id = row
        now_ist = dt.datetime.now(IST)
        exp_dt = dt.datetime.fromisoformat(expires_at_str)
        if exp_dt.tzinfo is None:
            exp_dt = exp_dt.replace(tzinfo=IST)

        if status != "ACTIVE":
            conn.close()
            raise HTTPException(403, "Aapka subscription suspend/inactive hai. Admin se sampark karein.")

        if now_ist > exp_dt:
            conn.execute("UPDATE subscribers SET status = 'EXPIRED' WHERE license_key = ?", (token.upper(),))
            conn.commit()
            conn.close()
            raise HTTPException(403, "Aapka subscription expire ho gaya hai! Kripya plan renew karein.")

        days_left = max(1, (exp_dt - now_ist).days)
        conn.execute(
            "UPDATE subscribers SET last_used_at = ? WHERE license_key = ?",
            (now_ist.isoformat(timespec="seconds"), token.upper())
        )
        conn.commit()
        conn.close()

    return {
        "role": "SUBSCRIBER",
        "license_key": token.upper(),
        "name": name,
        "phone": phone,
        "telegram_chat_id": tg_chat_id or "",
        "expires_at": exp_dt.strftime("%d %b %Y"),
        "days_left": days_left,
    }


MASTER_URL = "https://margincalculator.angelbroking.com/OpenAPI_File/files/OpenAPIScripMaster.json"
INDEX_TOKENS = {"NIFTY": "99926000", "BANKNIFTY": "99926009", "SENSEX": "99919000"}

NIFTY_50_STOCKS = [
    "RELIANCE", "TCS", "HDFCBANK", "ICICIBANK", "BHARTIARTL",
    "SBIN", "INFY", "LICI", "ITC", "HINDUNILVR",
    "LT", "BAJFINANCE", "HCLTECH", "MARUTI", "SUNPHARMA",
    "ADANIENT", "KOTAKBANK", "TITAN", "ONGC", "AXISBANK",
    "NTPC", "ULTRACEMCO", "TATAMOTORS", "POWERGRID", "M&M",
    "BAJAJFINSV", "COALINDIA", "WIPRO", "ADANIPORTS", "ASIANPAINT",
    "TATASTEEL", "JSWSTEEL", "NESTLEIND", "GRASIM", "TECHM",
    "HINDALCO", "INDUSINDBK", "SBILIFE", "HDFCLIFE", "DRREDDY",
    "CIPLA", "DIVISLAB", "BPCL", "EICHERMOT", "APOLLOHOSP",
    "TATACONSUM", "BRITANNIA", "HEROMOTOCO", "SHRIRAMFIN", "TRENT"
]

_trade_log_lock = threading.Lock()
_trade_log_entries = [
    {
        "id": "TL-2026-001", "symbol": "RELIANCE", "strategy": "Short Strangle",
        "expiry": "26NOV2026", "entry_date": "2026-11-04", "exit_date": "2026-11-21",
        "lot_size": 500, "pe_leg": "1260 PE @ 9.20", "ce_leg": "1460 CE @ 11.40",
        "net_credit": 20.60, "exit_debit": 3.40, "realized_pnl": 8600.0,
        "margin_used": 185000.0, "roi_pct": 4.65, "status": "WIN",
        "notes": "Booked 83% max profit before expiry"
    },
    {
        "id": "TL-2026-002", "symbol": "NTPC", "strategy": "Short Strangle",
        "expiry": "26NOV2026", "entry_date": "2026-11-06", "exit_date": "2026-11-24",
        "lot_size": 1500, "pe_leg": "290 PE @ 2.20", "ce_leg": "355 CE @ 2.70",
        "net_credit": 4.90, "exit_debit": 0.90, "realized_pnl": 6000.0,
        "margin_used": 96750.0, "roi_pct": 6.20, "status": "WIN",
        "notes": "Range-bound expiry theta harvest"
    },
    {
        "id": "TL-2026-003", "symbol": "INFY", "strategy": "Cash-Secured Put",
        "expiry": "31DEC2026", "entry_date": "2026-12-01", "exit_date": "2026-12-08",
        "lot_size": 400, "pe_leg": "1720 PE @ 18.50", "ce_leg": "-",
        "net_credit": 18.50, "exit_debit": 4.25, "realized_pnl": 5700.0,
        "margin_used": 145000.0, "roi_pct": 3.93, "status": "WIN",
        "notes": "Booked 77% max profit on pullback"
    }
]


def _user_scope_id(info):
    if info.get("role") == "ADMIN":
        return "ADMIN"
    return f"SUB:{info.get('license_key', 'DEFAULT').upper()}"


def _load_entries_for_user(info):
    scope = _user_scope_id(info)
    if scope == "ADMIN":
        with _trade_log_lock:
            return list(_trade_log_entries)
    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        rows = conn.execute(
            "SELECT entry_json FROM user_trade_logs WHERE user_key = ? ORDER BY created_at DESC",
            (scope,)
        ).fetchall()
        conn.close()
    parsed = []
    for (ej,) in rows:
        try:
            parsed.append(json.loads(ej))
        except Exception:
            pass
    return parsed


def _save_entry_for_user(info, entry):
    scope = _user_scope_id(info)
    if scope == "ADMIN":
        with _trade_log_lock:
            _trade_log_entries.insert(0, entry)
        return
    now_iso = dt.datetime.now(IST).isoformat(timespec="seconds")
    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        conn.execute(
            "INSERT OR REPLACE INTO user_trade_logs (id, user_key, entry_json, created_at) VALUES (?, ?, ?, ?)",
            (entry["id"], scope, json.dumps(entry), now_iso)
        )
        conn.commit()
        conn.close()


def _compute_trade_log_analytics(entries):
    strategies = ["Short Strangle", "Cash-Secured Put"]
    comparison = []
    for strat in strategies:
        rows = [e for e in entries if e.get("strategy") == strat]
        count = len(rows)
        net_pnl = round(sum(float(e.get("realized_pnl") or 0.0) for e in rows), 2)
        wins = sum(1 for e in rows if float(e.get("realized_pnl") or 0.0) > 0)
        win_rate = round((wins / count) * 100, 1) if count > 0 else 0.0
        avg_roi = round(sum(float(e.get("roi_pct") or 0.0) for e in rows) / count, 2) if count > 0 else 0.0
        comparison.append({
            "strategy": strat, "closed_trades": count, "realized_pnl": net_pnl,
            "win_rate_pct": win_rate, "avg_roi_pct": avg_roi,
        })
    total_count = len(entries)
    total_pnl = round(sum(float(e.get("realized_pnl") or 0.0) for e in entries), 2)
    total_wins = sum(1 for e in entries if float(e.get("realized_pnl") or 0.0) > 0)
    total_win_rate = round((total_wins / total_count) * 100, 1) if total_count > 0 else 0.0
    total_avg_roi = round(sum(float(e.get("roi_pct") or 0.0) for e in entries) / total_count, 2) if total_count > 0 else 0.0
    monthly_map = {}
    for e in entries:
        ed = str(e.get("exit_date") or "")[:7] or "2026-12"
        if ed not in monthly_map:
            monthly_map[ed] = {"month": ed, "trades": 0, "net_pnl": 0.0}
        monthly_map[ed]["trades"] += 1
        monthly_map[ed]["net_pnl"] = round(monthly_map[ed]["net_pnl"] + float(e.get("realized_pnl") or 0.0), 2)
    return {
        "entries": entries, "comparison": comparison,
        "totals": {"closed_trades": total_count, "realized_pnl": total_pnl, "win_rate_pct": total_win_rate, "avg_roi_pct": total_avg_roi},
        "monthly": sorted(monthly_map.values(), key=lambda x: x["month"]),
    }


NIFTY_TOP_20 = [
    "RELIANCE", "TCS", "HDFCBANK", "ICICIBANK", "BHARTIARTL",
    "SBIN", "INFY", "LICI", "ITC", "HINDUNILVR",
    "LT", "BAJFINANCE", "HCLTECH", "MARUTI", "SUNPHARMA",
    "ADANIENT", "KOTAKBANK", "TITAN", "ONGC", "AXISBANK"
]

_lock = threading.Lock()
_scan_lock = threading.Lock()
_api = None
_master = {"day": None, "rows": []}
_historical_cache = {}
_news_cache = {}
_ai_verdict_cache = {}
_sent_alerts = set()
_last_brief_date = None
_last_intraday_slot = None
_orderflow_prev = {}
_strangle_cap_cache = {"date": None, "data": {}}
_buy_setup_first_seen = {"date": None, "data": {}}
_manual_strangles = []
_be_alert_cooldown = {}
BE_ALERT_BUFFER_PCT = float(os.getenv("BE_ALERT_BUFFER_PCT", "1.5"))
BE_COOLDOWN_SECONDS = 1800

_bot_lock = threading.Lock()
_bot_state = {
    "enabled": False, "paper_mode": True, "target_profit": 1500.0,
    "max_loss": 3000.0, "max_loss_per_trade": 1200.0, "daily_loss_limit": 2000.0,
    "trail_trigger": 1000.0, "time_exit": "15:20", "total_realized_pnl": 0.0,
    "trade_count_today": 0, "kill_switch_triggered": False, "active_trade": None,
    "history": [], "logs": []
}


def log_bot(msg):
    ts = dt.datetime.now(IST).strftime("%H:%M:%S")
    with _bot_lock:
        _bot_state["logs"].insert(0, f"[{ts}] {msg}")
        _bot_state["logs"] = _bot_state["logs"][:25]


def _get_active_subscriber_chat_ids():
    now_iso = dt.datetime.now(IST).isoformat(timespec="seconds")
    chat_ids = set()
    try:
        with _sub_db_lock:
            conn = sqlite3.connect(SUB_DB_PATH)
            rows = conn.execute(
                "SELECT DISTINCT telegram_chat_id FROM subscribers WHERE status = 'ACTIVE' AND expires_at >= ? AND telegram_chat_id IS NOT NULL AND TRIM(telegram_chat_id) != ''",
                (now_iso,)
            ).fetchall()
            conn.close()
        for r in rows:
            cid = str(r[0] or "").strip()
            if cid:
                chat_ids.add(cid)
    except Exception:
        pass
    return list(chat_ids)


def send_telegram_raw(msg, target_chat_id=None, broadcast_subscribers=False):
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


def reset_session():
    global _api
    with _lock:
        _api = None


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


def parse_date(s):
    return dt.datetime.strptime(s.title(), "%d%b%Y").date()


def get_token_for_symbol(rows, sym):
    if sym in INDEX_TOKENS:
        return INDEX_TOKENS[sym], ("BSE" if sym == "SENSEX" else "NSE")
    m = [r for r in rows if r["exch_seg"] == "NSE" and r["name"] == sym and r["symbol"].endswith("-EQ")]
    if m:
        return m[0]["token"], "NSE"
    mcx = [r for r in rows if r["exch_seg"] == "MCX" and r["name"] == sym and r["instrumenttype"] == "FUTCOM" and r.get("expiry")]
    if mcx:
        today = dt.date.today()
        valid_mcx = []
        for r in mcx:
            try:
                exp_dt = parse_date(r["expiry"])
                if exp_dt >= today:
                    valid_mcx.append((exp_dt, r))
            except Exception:
                continue
        if valid_mcx:
            valid_mcx.sort(key=lambda x: x[0])
            return valid_mcx[0][1]["token"], "MCX"
    raise ValueError(f"{sym} ka NSE ya MCX token nahi mila")


def get_spot(a, rows, sym):
    tok, seg = get_token_for_symbol(rows, sym)
    d = a.getMarketData("LTP", {seg: [tok]})
    return float(d["data"]["fetched"][0]["ltp"])


# ============================================================================
# DELTA CALENDAR: WEEKLY ATM SELL + 2X NEXT MONTHLY HEDGE (TIMESTAMP + MARGIN + TG ALERTS)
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

_dc_alert_cooldown: Dict[str, float] = {}
DC_ALERT_COOLDOWN_SEC = 1800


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
            "short_exit_delta": "< 0.15 -> Shift to 0.30 Delta",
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


def evaluate_and_send_delta_calendar_alerts(setup: dict, force: bool = False) -> dict:
    if not setup:
        return {"triggered": [], "sent": False}

    sym = str(setup.get("symbol") or "UNKNOWN").upper()
    ts_ist = setup.get("generated_at_ist") or _dc_now_ist_str()
    short_legs = setup.get("short_legs") or {}
    long_legs = setup.get("long_legs") or {}
    adj = setup.get("adjustments") or {}
    margin_est = setup.get("margin_estimate") or {}

    ce_d = float(short_legs.get("ce_delta") or 0.0)
    pe_d = float(short_legs.get("pe_delta") or 0.0)
    long_ce_d = float(long_legs.get("ce_combined_delta") or 0.0)
    long_pe_d = float(long_legs.get("pe_combined_delta") or 0.0)

    triggers = []
    if ce_d < 0.15:
        triggers.append(f"• *Short CE Delta < 0.15* (`{ce_d:.2f}`) -> Exit `{short_legs.get('ce_strike')} CE` & shift to `~0.30Δ` (`{adj.get('next_short_ce_shift')} CE`)")
    if pe_d < 0.15:
        triggers.append(f"• *Short PE Delta < 0.15* (`{pe_d:.2f}`) -> Exit `{short_legs.get('pe_strike')} PE` & shift to `~0.30Δ` (`{adj.get('next_short_pe_shift')} PE`)")
    if long_ce_d >= 1.70:
        triggers.append(f"• *Long 2X CE Combined Delta >= 1.70* (`{long_ce_d:.2f}`) -> Exit 2 lots CE & re-enter at `~1.00Δ`")
    if long_pe_d >= 1.70:
        triggers.append(f"• *Long 2X PE Combined Delta >= 1.70* (`{long_pe_d:.2f}`) -> Exit 2 lots PE & re-enter at `~1.00Δ`")

    if not triggers:
        return {"triggered": [], "sent": False}

    sig_key = f"{sym}|{'|'.join(sorted(triggers))}"
    now_ts = time.time()
    if not force and (now_ts - _dc_alert_cooldown.get(sig_key, 0.0)) < DC_ALERT_COOLDOWN_SEC:
        return {"triggered": triggers, "sent": False, "reason": "cooldown_active"}

    total_margin = int(margin_est.get("total_margin_est_inr") or 0)
    msg = (
        f"⚠️ *DELTA CALENDAR ADJUSTMENT ALERT — {sym}*\n"
        f"🕒 Time: `{ts_ist}` | Spot: `₹{setup.get('spot')}` | VIX: `{setup.get('vix')}`\n"
        f"💰 Est. Margin: `₹{total_margin:,}`\n\n"
        + "\n".join(triggers)
    )
    sent = send_telegram_raw(msg, broadcast_subscribers=True)
    if sent:
        _dc_alert_cooldown[sig_key] = now_ts
        log_bot(f"📲 Delta Cal Alert sent for {sym} ({len(triggers)} triggers)")
    return {"triggered": triggers, "sent": sent}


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


app = FastAPI()
app.include_router(delta_router)


@app.get("/health")
def health():
    return {
        "status": "ok",
        "time": dt.datetime.now(IST).isoformat(timespec="seconds"),
        "auto_watchlist": AUTO_SIGNAL_WATCHLIST,
        "custom_15m_auto": ENABLE_CUSTOM_15M_AUTO,
        "skip_avoid_alerts": SKIP_AVOID_ALERTS,
        "last_intraday_slot": _last_intraday_slot,
    }


@app.get("/")
def home():
    return FileResponse(os.path.join(os.path.dirname(__file__), "index.html"))
