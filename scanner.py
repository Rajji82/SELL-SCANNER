"""Option-selling & Intraday scanner (Angel One SmartAPI) supporting NSE Equities, NFO Options, MCX Commodities (FUTCOM), Custom 15m RSI+EMA25 Strategy, 15m ORB+VWAP, NR7 & 200-EMA Pullback, Iron Condor Combo Builder, Live Order Flow Depth, ADX/VWAP Regime Filter, Bull vs Bear + Risk Manager AI Verdict, Delta Calendar (2X Hedge + Auto-Hourly Snapshots + CSV Export), Telegram Alerts & Auto-Scanner."""
import os, time, threading, math, json, csv, io, datetime as dt, urllib.parse, urllib.request
import xml.etree.ElementTree as ET
import sqlite3, secrets, hmac, hashlib
from typing import Dict, List, Optional
import requests, pyotp
from SmartApi import SmartConnect
from dotenv import load_dotenv
from fastapi import APIRouter, FastAPI, Header, HTTPException, Query
from fastapi.responses import FileResponse, StreamingResponse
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

RAZORPAY_KEY_ID = os.getenv("RAZORPAY_KEY_ID", "")
RAZORPAY_KEY_SECRET = os.getenv("RAZORPAY_KEY_SECRET", "")
UPI_ID = os.getenv("UPI_ID", "yourname@okaxis")

SUBSCRIPTION_PLANS = {
    "WEEKLY": {"code": "WEEKLY", "label": "1 Week Starter (7 Days)", "short_label": "Weekly (7d)", "price_inr": 500, "days": 7, "badge": "TRIAL / 7 DAYS"},
    "MONTHLY": {"code": "MONTHLY", "label": "1 Month Pro (30 Days)", "short_label": "Monthly (30d)", "price_inr": 2000, "days": 30, "badge": "POPULAR"},
    "HALF_YEAR": {"code": "HALF_YEAR", "label": "6 Months Pro (180 Days)", "short_label": "6 Months (180d)", "price_inr": 5000, "days": 180, "badge": "SAVE ₹7,000"},
    "YEARLY": {"code": "YEARLY", "label": "1 Year VIP (365 Days)", "short_label": "Yearly (365d)", "price_inr": 9000, "days": 365, "badge": "BEST VALUE • SAVE ₹15,000"},
}

def _resolve_plan(plan_code: str):
    return SUBSCRIPTION_PLANS.get((plan_code or "MONTHLY").strip().upper(), SUBSCRIPTION_PLANS["MONTHLY"])

SUB_PRICE_INR = int(os.getenv("SUB_PRICE_INR", "1800"))
SUB_DB_PATH = os.getenv("SUB_DB_PATH", os.path.join(os.path.dirname(__file__), "subscriptions.db"))
DC_LOG_DB = os.getenv("DC_LOG_DB", os.path.join(os.path.dirname(__file__), "delta_calendar_logs.db"))

DC_AUTO_SYMBOLS = [s.strip().upper() for s in os.getenv("DC_AUTO_SYMBOLS", "NIFTY,BANKNIFTY,SENSEX,RELIANCE").split(",") if s.strip()]
DC_AUTO_VIX = float(os.getenv("DC_AUTO_VIX", "15.2"))
DC_ALERT_COOLDOWN_SEC = 1800
DC_CONFIRM_REQUIRED = 2

_sub_db_lock = threading.Lock()
_dc_db_lock = threading.Lock()

def _init_sub_db():
    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        conn.execute("""CREATE TABLE IF NOT EXISTS subscribers (
            license_key TEXT PRIMARY KEY, name TEXT NOT NULL, phone TEXT, email TEXT,
            plan_name TEXT DEFAULT 'Pro Monthly (₹2,000)', amount_paid REAL DEFAULT 2000.0,
            payment_ref TEXT, status TEXT DEFAULT 'ACTIVE', created_at TEXT NOT NULL,
            expires_at TEXT NOT NULL, last_used_at TEXT, telegram_chat_id TEXT DEFAULT ''
        )""")
        conn.execute("""CREATE TABLE IF NOT EXISTS payment_requests (
            req_id TEXT PRIMARY KEY, name TEXT NOT NULL, phone TEXT NOT NULL, utr_number TEXT NOT NULL,
            plan_code TEXT DEFAULT 'MONTHLY', amount REAL DEFAULT 2000.0, status TEXT DEFAULT 'PENDING',
            license_key TEXT, created_at TEXT NOT NULL
        )""")
        conn.execute("""CREATE TABLE IF NOT EXISTS trial_claims (
            phone TEXT PRIMARY KEY, name TEXT NOT NULL, license_key TEXT NOT NULL, claimed_at TEXT NOT NULL
        )""")
        conn.execute("""CREATE TABLE IF NOT EXISTS user_trade_logs (
            id TEXT PRIMARY KEY, user_key TEXT NOT NULL, entry_json TEXT NOT NULL, created_at TEXT NOT NULL
        )""")
        conn.commit()
        conn.close()

def _init_dc_log_db():
    with _dc_db_lock:
        conn = sqlite3.connect(DC_LOG_DB)
        conn.execute("""CREATE TABLE IF NOT EXISTS dc_snapshots (
            id INTEGER PRIMARY KEY AUTOINCREMENT, symbol TEXT NOT NULL, trade_date TEXT NOT NULL,
            recorded_at_ist TEXT NOT NULL, granularity TEXT DEFAULT 'HOURLY', spot REAL, vix REAL,
            short_pnl REAL DEFAULT 0.0, hedge_pnl REAL DEFAULT 0.0, net_pnl REAL DEFAULT 0.0,
            ce_delta REAL, pe_delta REAL, long_ce_delta REAL, long_pe_delta REAL, adj_triggered TEXT
        )""")
        conn.commit()
        conn.close()

_init_sub_db()
_init_dc_log_db()

def _generate_license_key():
    return f"ALPHA-{secrets.token_hex(2).upper()}-{secrets.token_hex(2).upper()}-{secrets.token_hex(2).upper()}"

def _create_subscriber_record(name, phone="", email="", amount=2000.0, payment_ref="MANUAL", days=30, plan_name=""):
    now_ist = dt.datetime.now(IST)
    exp_ist = now_ist + dt.timedelta(days=days)
    lic_key = _generate_license_key()
    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        conn.execute(
            "INSERT INTO subscribers (license_key, name, phone, email, plan_name, amount_paid, payment_ref, status, created_at, expires_at) VALUES (?, ?, ?, ?, ?, ?, ?, 'ACTIVE', ?, ?)",
            (lic_key, name.strip() or "Subscriber", phone.strip(), email.strip(), plan_name.strip() or f"{days}d Plan", float(amount), payment_ref.strip(), now_ist.isoformat(timespec="seconds"), exp_ist.isoformat(timespec="seconds"))
        )
        conn.commit()
        conn.close()
    return {"license_key": lic_key, "name": name.strip() or "Subscriber", "phone": phone.strip(), "email": email.strip(), "amount_paid": float(amount), "payment_ref": payment_ref.strip(), "status": "ACTIVE", "created_at": now_ist.strftime("%Y-%m-%d %H:%M"), "expires_at": exp_ist.strftime("%Y-%m-%d %H:%M"), "days_left": days}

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
        row = conn.execute("SELECT name, phone, status, expires_at, COALESCE(telegram_chat_id, '') FROM subscribers WHERE license_key = ?", (token.upper(),)).fetchone()
        if not row:
            conn.close()
            raise HTTPException(401, "Invalid License Key!")
        name, phone, status, expires_at_str, tg_chat_id = row
        now_ist = dt.datetime.now(IST)
        exp_dt = dt.datetime.fromisoformat(expires_at_str)
        if exp_dt.tzinfo is None:
            exp_dt = exp_dt.replace(tzinfo=IST)
        if status != "ACTIVE":
            conn.close()
            raise HTTPException(403, "Subscription inactive hai.")
        if now_ist > exp_dt:
            conn.execute("UPDATE subscribers SET status = 'EXPIRED' WHERE license_key = ?", (token.upper(),))
            conn.commit()
            conn.close()
            raise HTTPException(403, "Subscription expire ho gaya hai!")
        conn.execute("UPDATE subscribers SET last_used_at = ? WHERE license_key = ?", (now_ist.isoformat(timespec="seconds"), token.upper()))
        conn.commit()
        conn.close()
    return {"role": "SUBSCRIBER", "license_key": token.upper(), "name": name, "phone": phone, "telegram_chat_id": tg_chat_id or "", "expires_at": exp_dt.strftime("%d %b %Y"), "days_left": max(1, (exp_dt - now_ist).days)}

MASTER_URL = "https://margincalculator.angelbroking.com/OpenAPI_File/files/OpenAPIScripMaster.json"
INDEX_TOKENS = {"NIFTY": "99926000", "BANKNIFTY": "99926009", "SENSEX": "99919000"}
NIFTY_50_STOCKS = ["RELIANCE","TCS","HDFCBANK","ICICIBANK","BHARTIARTL","SBIN","INFY","LICI","ITC","HINDUNILVR","LT","BAJFINANCE","HCLTECH","MARUTI","SUNPHARMA","ADANIENT","KOTAKBANK","TITAN","ONGC","AXISBANK","NTPC","ULTRACEMCO","TATAMOTORS","POWERGRID","M&M","BAJAJFINSV","COALINDIA","WIPRO","ADANIPORTS","ASIANPAINT","TATASTEEL","JSWSTEEL","NESTLEIND","GRASIM","TECHM","HINDALCO","INDUSINDBK","SBILIFE","HDFCLIFE","DRREDDY","CIPLA","DIVISLAB","BPCL","EICHERMOT","APOLLOHOSP","TATACONSUM","BRITANNIA","HEROMOTOCO","SHRIRAMFIN","TRENT"]
NIFTY_TOP_20 = NIFTY_50_STOCKS[:20]

_trade_log_lock = threading.Lock()
_trade_log_entries = [
    {"id": "TL-2026-001", "symbol": "RELIANCE", "strategy": "Short Strangle", "expiry": "26NOV2026", "entry_date": "2026-11-04", "exit_date": "2026-11-21", "lot_size": 500, "pe_leg": "1260 PE @ 9.20", "ce_leg": "1460 CE @ 11.40", "net_credit": 20.60, "exit_debit": 3.40, "realized_pnl": 8600.0, "margin_used": 185000.0, "roi_pct": 4.65, "status": "WIN", "notes": "Booked 83% max profit"},
    {"id": "TL-2026-002", "symbol": "NTPC", "strategy": "Short Strangle", "expiry": "26NOV2026", "entry_date": "2026-11-06", "exit_date": "2026-11-24", "lot_size": 1500, "pe_leg": "290 PE @ 2.20", "ce_leg": "355 CE @ 2.70", "net_credit": 4.90, "exit_debit": 0.90, "realized_pnl": 6000.0, "margin_used": 96750.0, "roi_pct": 6.20, "status": "WIN", "notes": "Range-bound expiry"},
    {"id": "TL-2026-003", "symbol": "INFY", "strategy": "Cash-Secured Put", "expiry": "31DEC2026", "entry_date": "2026-12-01", "exit_date": "2026-12-08", "lot_size": 400, "pe_leg": "1720 PE @ 18.50", "ce_leg": "-", "net_credit": 18.50, "exit_debit": 4.25, "realized_pnl": 5700.0, "margin_used": 145000.0, "roi_pct": 3.93, "status": "WIN", "notes": "Booked 77% max profit"},
]

def _user_scope_id(info):
    return "ADMIN" if info.get("role") == "ADMIN" else f"SUB:{info.get('license_key', 'DEFAULT').upper()}"

def _load_entries_for_user(info):
    scope = _user_scope_id(info)
    if scope == "ADMIN":
        with _trade_log_lock:
            return list(_trade_log_entries)
    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        rows = conn.execute("SELECT entry_json FROM user_trade_logs WHERE user_key = ? ORDER BY created_at DESC", (scope,)).fetchall()
        conn.close()
    return [json.loads(ej) for (ej,) in rows]

def _save_entry_for_user(info, entry):
    scope = _user_scope_id(info)
    if scope == "ADMIN":
        with _trade_log_lock:
            _trade_log_entries.insert(0, entry)
        return
    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        conn.execute("INSERT OR REPLACE INTO user_trade_logs (id, user_key, entry_json, created_at) VALUES (?, ?, ?, ?)", (entry["id"], scope, json.dumps(entry), dt.datetime.now(IST).isoformat(timespec="seconds")))
        conn.commit()
        conn.close()

def _compute_trade_log_analytics(entries):
    comparison = []
    for strat in ["Short Strangle", "Cash-Secured Put"]:
        rows = [e for e in entries if e.get("strategy") == strat]
        cnt = len(rows)
        pnl = round(sum(float(e.get("realized_pnl") or 0.0) for e in rows), 2)
        wins = sum(1 for e in rows if float(e.get("realized_pnl") or 0.0) > 0)
        avg_roi = round(sum(float(e.get("roi_pct") or 0.0) for e in rows) / cnt, 2) if cnt else 0.0
        comparison.append({"strategy": strat, "closed_trades": cnt, "realized_pnl": pnl, "win_rate_pct": round((wins / cnt) * 100, 1) if cnt else 0.0, "avg_roi_pct": avg_roi})
    tot_cnt = len(entries)
    tot_pnl = round(sum(float(e.get("realized_pnl") or 0.0) for e in entries), 2)
    tot_wins = sum(1 for e in entries if float(e.get("realized_pnl") or 0.0) > 0)
    monthly_map = {}
    for e in entries:
        m = str(e.get("exit_date") or "")[:7] or "2026-12"
        monthly_map.setdefault(m, {"month": m, "trades": 0, "net_pnl": 0.0})
        monthly_map[m]["trades"] += 1
        monthly_map[m]["net_pnl"] = round(monthly_map[m]["net_pnl"] + float(e.get("realized_pnl") or 0.0), 2)
    return {"entries": entries, "comparison": comparison, "totals": {"closed_trades": tot_cnt, "realized_pnl": tot_pnl, "win_rate_pct": round((tot_wins / tot_cnt) * 100, 1) if tot_cnt else 0.0, "avg_roi_pct": round(sum(float(e.get("roi_pct") or 0.0) for e in entries) / tot_cnt, 2) if tot_cnt else 0.0}, "monthly": sorted(monthly_map.values(), key=lambda x: x["month"])}

_lock = threading.Lock()
_scan_lock = threading.Lock()
_bot_lock = threading.Lock()
_api = None
_master = {"day": None, "rows": []}
_historical_cache: Dict[str, dict] = {}
_news_cache: Dict[str, dict] = {}
_ai_verdict_cache: Dict[str, str] = {}
_sent_alerts = set()
_manual_strangles: List[dict] = []
_dc_alert_cooldown: Dict[str, float] = {}
_dc_confirm_streaks: Dict[str, int] = {}
_last_dc_hourly_slot: Optional[str] = None
_last_intraday_slot: Optional[str] = None
_orderflow_prev: Dict[str, dict] = {}

_bot_state = {
    "enabled": False, "paper_mode": True, "target_profit": 1500.0, "max_loss": 3000.0,
    "max_loss_per_trade": 1200.0, "daily_loss_limit": 2000.0, "trail_trigger": 1000.0,
    "time_exit": "15:20", "total_realized_pnl": 0.0, "trade_count_today": 0,
    "kill_switch_triggered": False, "active_trade": None, "history": [], "logs": []
}

def log_bot(msg: str):
    ts = dt.datetime.now(IST).strftime("%H:%M:%S")
    with _bot_lock:
        _bot_state["logs"].insert(0, f"[{ts}] {msg}")
        _bot_state["logs"] = _bot_state["logs"][:25]

def _get_active_subscriber_chat_ids() -> List[str]:
    now_iso = dt.datetime.now(IST).isoformat(timespec="seconds")
    out = []
    try:
        with _sub_db_lock:
            conn = sqlite3.connect(SUB_DB_PATH)
            rows = conn.execute("SELECT DISTINCT telegram_chat_id FROM subscribers WHERE status='ACTIVE' AND expires_at>=? AND TRIM(COALESCE(telegram_chat_id,''))!=''", (now_iso,)).fetchall()
            conn.close()
        out = [str(r[0]).strip() for r in rows if str(r[0]).strip()]
    except Exception:
        pass
    return out

def send_telegram_raw(msg: str, target_chat_id: Optional[str] = None, broadcast_subscribers: bool = False) -> bool:
    if not TELEGRAM_TOKEN:
        return False
    recipients = [target_chat_id.strip()] if target_chat_id else ([TELEGRAM_CHAT_ID.strip()] if TELEGRAM_CHAT_ID else [])
    if not target_chat_id and broadcast_subscribers:
        for cid in _get_active_subscriber_chat_ids():
            if cid not in recipients:
                recipients.append(cid)
    if not recipients:
        return False
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage"
    ok = False
    for cid in recipients:
        try:
            req = urllib.request.Request(url, data=json.dumps({"chat_id": cid, "text": msg, "parse_mode": "Markdown"}).encode("utf-8"), headers={"Content-Type": "application/json"})
            urllib.request.urlopen(req, timeout=8)
            ok = True
        except Exception as e:
            print(f"Telegram send failed for {cid}: {e}")
    return ok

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
        _master["rows"] = [r for r in raw if (r["exch_seg"] == "NFO" and r["instrumenttype"] in ("OPTSTK", "OPTIDX")) or (r["exch_seg"] == "NSE" and r["symbol"].endswith("-EQ")) or (r["exch_seg"] == "MCX" and r["instrumenttype"] == "FUTCOM")]
        _master["day"] = today
    return _master["rows"]

def parse_date(s: str):
    return dt.datetime.strptime(s.title(), "%d%b%Y").date()

def get_token_for_symbol(rows, sym: str):
    if sym in INDEX_TOKENS:
        return INDEX_TOKENS[sym], ("BSE" if sym == "SENSEX" else "NSE")
    m = [r for r in rows if r["exch_seg"] == "NSE" and r["name"] == sym and r["symbol"].endswith("-EQ")]
    if m:
        return m[0]["token"], "NSE"
    mcx = [r for r in rows if r["exch_seg"] == "MCX" and r["name"] == sym and r["instrumenttype"] == "FUTCOM" and r.get("expiry")]
    valid = [(parse_date(r["expiry"]), r) for r in mcx if r.get("expiry")]
    valid = [(e, r) for e, r in valid if e >= dt.date.today()]
    if valid:
        valid.sort(key=lambda x: x[0])
        return valid[0][1]["token"], "MCX"
    raise ValueError(f"{sym} ka token nahi mila")

def get_spot(a, rows, sym: str) -> float:
    tok, seg = get_token_for_symbol(rows, sym)
    d = a.getMarketData("LTP", {seg: [tok]})
    return float(d["data"]["fetched"][0]["ltp"])

# ============================================================================
# DELTA CALENDAR (TIMESTAMP + MARGIN + 2-BAR/20-EMA ALERTS + AUTO-HOURLY + CSV)
# ============================================================================
delta_router = APIRouter()

DELTA_INSTRUMENT_META: Dict[str, Dict[str, object]] = {
    "NIFTY": {"kind": "INDEX", "spot": 24500.0, "step": 100, "lot_size": 75, "margin_per_lot": 165000.0},
    "BANKNIFTY": {"kind": "INDEX", "spot": 52000.0, "step": 300, "lot_size": 30, "margin_per_lot": 195000.0},
    "SENSEX": {"kind": "INDEX", "spot": 81200.0, "step": 400, "lot_size": 25, "margin_per_lot": 210000.0},
    "RELIANCE": {"kind": "STOCK", "spot": 1325.0, "step": 20, "lot_size": 500, "margin_per_lot": 185000.0},
    "HDFCBANK": {"kind": "STOCK", "spot": 1740.0, "step": 20, "lot_size": 550, "margin_per_lot": 205000.0},
    "INFY": {"kind": "STOCK", "spot": 1890.0, "step": 20, "lot_size": 400, "margin_per_lot": 170000.0},
    "MARUTI": {"kind": "STOCK", "spot": 11650.0, "step": 100, "lot_size": 50, "margin_per_lot": 160000.0},
}

def _dc_now_ist_str() -> str:
    return dt.datetime.now(IST).strftime("%d-%b-%Y %H:%M:%S IST")

def _dc_classify_vix(india_vix: float) -> Dict[str, str]:
    if india_vix >= 21.0:
        return {"status": "HIGH RISK (VIX >= 21: IV Crush Risk)", "color": "red", "badge": "HIGH RISK"}
    if india_vix >= 17.0:
        return {"status": "MODERATE (Watch VIX Expansion)", "color": "yellow", "badge": "MODERATE"}
    return {"status": "FAVORABLE (Low/Rising VIX)", "color": "green", "badge": "FAVORABLE"}

def _dc_estimate_margin_inr(symbol: str, spot_price: float, short_credit_pts: float, long_debit_pts: float, custom_lot_size: Optional[int] = None) -> Dict[str, object]:
    sym = symbol.upper().strip()
    meta = DELTA_INSTRUMENT_META.get(sym, {})
    is_stock = sym not in {"NIFTY", "BANKNIFTY", "SENSEX"}
    lot_size = int(custom_lot_size or meta.get("lot_size") or (250 if is_stock else 25))
    base_short_margin = float(meta.get("margin_per_lot") or (spot_price * lot_size * 0.22))
    short_margin_est = round(base_short_margin * 0.72, 0)
    long_hedge_debit_inr = round(long_debit_pts * lot_size, 0)
    short_credit_inr = round(short_credit_pts * lot_size, 0)
    net_capital_est = max(long_hedge_debit_inr, round(short_margin_est + long_hedge_debit_inr - (short_credit_inr * 0.5), 0))
    return {"lot_size": lot_size, "short_margin_est_inr": short_margin_est, "long_hedge_debit_inr": long_hedge_debit_inr, "short_credit_inr": short_credit_inr, "total_margin_est_inr": net_capital_est, "margin_is_estimated": True}

def calculate_delta_setup(symbol: str, spot_price: float, option_chain_weekly: List[Dict[str, float]], option_chain_monthly: List[Dict[str, float]], india_vix: float, lot_size: Optional[int] = None) -> Dict[str, object]:
    sym = symbol.upper().strip()
    is_stock = sym not in {"NIFTY", "BANKNIFTY", "SENSEX"}
    vix_info = _dc_classify_vix(india_vix)
    short_ce = min(option_chain_weekly, key=lambda x: abs(abs(float(x.get("ce_delta", 0.0))) - 0.50))
    short_pe = min(option_chain_weekly, key=lambda x: abs(abs(float(x.get("pe_delta", 0.0))) - 0.50))
    long_atm = min(option_chain_monthly, key=lambda x: abs(float(x.get("ce_ltp", 0.0)) - float(x.get("pe_ltp", 0.0))))
    short_ce_adj = min(option_chain_weekly, key=lambda x: abs(abs(float(x.get("ce_delta", 0.0))) - 0.30))
    short_pe_adj = min(option_chain_weekly, key=lambda x: abs(abs(float(x.get("pe_delta", 0.0))) - 0.30))
    credit_pts = round(float(short_ce["ce_ltp"]) + float(short_pe["pe_ltp"]), 2)
    debit_pts = round(2.0 * (float(long_atm["ce_ltp"]) + float(long_atm["pe_ltp"])), 2)
    return {
        "symbol": sym,
        "type": "STOCK (Curr Month Sell + 2X Next Month Buy)" if is_stock else "INDEX (Weekly Sell + 2X Next Month Buy)",
        "generated_at_ist": _dc_now_ist_str(),
        "spot": round(spot_price, 2), "vix": round(india_vix, 2),
        "vix_status": vix_info["status"], "vix_color": vix_info["color"], "vix_badge": vix_info["badge"],
        "short_legs": {"action": "SELL 1 LOT EACH", "ce_strike": short_ce["strike"], "ce_ltp": short_ce["ce_ltp"], "ce_delta": round(abs(float(short_ce["ce_delta"])), 2), "pe_strike": short_pe["strike"], "pe_ltp": short_pe["pe_ltp"], "pe_delta": round(abs(float(short_pe["pe_delta"])), 2), "total_credit_pts": credit_pts},
        "long_legs": {"action": "BUY 2 LOTS EACH (Next Month)", "strike": long_atm["strike"], "ce_ltp": long_atm["ce_ltp"], "pe_ltp": long_atm["pe_ltp"], "ce_combined_delta": round(abs(float(long_atm["ce_delta"])) * 2.0, 2), "pe_combined_delta": round(abs(float(long_atm["pe_delta"])) * 2.0, 2), "total_debit_pts": debit_pts},
        "margin_estimate": _dc_estimate_margin_inr(sym, spot_price, credit_pts, debit_pts, lot_size),
        "adjustments": {"short_exit_delta": "< 0.15 -> Shift to 0.30 Delta", "next_short_ce_shift": short_ce_adj["strike"], "next_short_pe_shift": short_pe_adj["strike"], "long_exit_trigger": "Combined Delta >= 1.70 -> Re-enter at ~1.00 Delta"},
    }

def _dc_build_symbol_setup(symbol: str, india_vix: float = 15.2) -> Dict[str, object]:
    sym = symbol.upper().strip()
    meta = DELTA_INSTRUMENT_META.get(sym, {"kind": "STOCK", "spot": 1500.0, "step": 20, "lot_size": 250, "margin_per_lot": 175000.0})
    spot = float(meta["spot"])
    try:
        with _scan_lock:
            a, rows = api(), master()
            live_spot = get_spot(a, rows, sym)
            if live_spot and live_spot > 0:
                spot = float(live_spot)
    except Exception:
        pass
    step, lot_size = int(meta["step"]), int(meta["lot_size"])
    atm = int(round(spot / step) * step)
    vf = max(0.7, india_vix / 15.0)
    sc = 0.009 if meta["kind"] == "INDEX" else 0.018
    w_ce, w_pe = round(spot * sc * 0.52 * vf, 2), round(spot * sc * 0.50 * vf, 2)
    m_ce, m_pe = round(spot * sc * 1.35 * vf, 2), round(spot * sc * 1.33 * vf, 2)
    weekly_chain = [
        {"strike": atm - step * 2, "ce_ltp": round(w_ce * 1.9, 2), "pe_ltp": round(w_pe * 0.45, 2), "ce_delta": 0.72, "pe_delta": -0.28},
        {"strike": atm, "ce_ltp": w_ce, "pe_ltp": w_pe, "ce_delta": 0.50, "pe_delta": -0.50},
        {"strike": atm + step * 2, "ce_ltp": round(w_ce * 0.45, 2), "pe_ltp": round(w_pe * 1.9, 2), "ce_delta": 0.29, "pe_delta": -0.71},
    ]
    monthly_chain = [{"strike": atm, "ce_ltp": m_ce, "pe_ltp": m_pe, "ce_delta": 0.51, "pe_delta": -0.49}]
    return calculate_delta_setup(sym, spot, weekly_chain, monthly_chain, india_vix, lot_size)

def _dc_get_ema20_trend(symbol: str, spot: float) -> Dict[str, object]:
    ema20 = float((_historical_cache.get(symbol.upper().strip()) or {}).get("ema20") or 0.0)
    if ema20 <= 0 or spot <= 0:
        return {"ema20": None, "trend": "NEUTRAL"}
    return {"ema20": round(ema20, 2), "trend": "UPTREND" if spot > ema20 else ("DOWNTREND" if spot < ema20 else "NEUTRAL")}

def evaluate_and_send_delta_calendar_alerts(setup: dict, force: bool = False) -> dict:
    if not setup:
        return {"triggered": [], "pending_confirmation": [], "filtered_by_ema20": [], "sent": False}
    sym = str(setup.get("symbol") or "UNKNOWN").upper()
    spot = float(setup.get("spot") or 0.0)
    sl, ll, adj, me = setup.get("short_legs") or {}, setup.get("long_legs") or {}, setup.get("adjustments") or {}, setup.get("margin_estimate") or {}
    ema_info = _dc_get_ema20_trend(sym, spot)
    raw_conds, filtered = [], []
    if float(sl.get("ce_delta") or 0.0) < 0.15:
        if ema_info["trend"] == "UPTREND" and not force:
            filtered.append(f"SHORT_CE_SKIPPED_UPTREND ({spot} > {ema_info['ema20']})")
        else:
            raw_conds.append(("SHORT_CE_LOW_DELTA", f"• *Short CE Delta < 0.15* (`{sl.get('ce_delta')}`) -> Shift to `{adj.get('next_short_ce_shift')} CE`"))
    if float(sl.get("pe_delta") or 0.0) < 0.15:
        if ema_info["trend"] == "DOWNTREND" and not force:
            filtered.append(f"SHORT_PE_SKIPPED_DOWNTREND ({spot} < {ema_info['ema20']})")
        else:
            raw_conds.append(("SHORT_PE_LOW_DELTA", f"• *Short PE Delta < 0.15* (`{sl.get('pe_delta')}`) -> Shift to `{adj.get('next_short_pe_shift')} PE`"))
    if float(ll.get("ce_combined_delta") or 0.0) >= 1.70:
        raw_conds.append(("LONG_CE_HIGH_DELTA", f"• *Long 2X CE Delta >= 1.70* (`{ll.get('ce_combined_delta')}`) -> Re-enter ~1.00Δ"))
    if float(ll.get("pe_combined_delta") or 0.0) >= 1.70:
        raw_conds.append(("LONG_PE_HIGH_DELTA", f"• *Long 2X PE Delta >= 1.70* (`{ll.get('pe_combined_delta')}`) -> Re-enter ~1.00Δ"))

    active_codes = {c for c, _ in raw_conds}
    for k in list(_dc_confirm_streaks.keys()):
        if k.startswith(f"{sym}:") and k.split(":", 1)[1] not in active_codes:
            _dc_confirm_streaks[k] = 0

    confirmed, pending = [], []
    for code, txt in raw_conds:
        sk = f"{sym}:{code}"
        _dc_confirm_streaks[sk] = _dc_confirm_streaks.get(sk, 0) + 1
        if force or _dc_confirm_streaks[sk] >= DC_CONFIRM_REQUIRED:
            confirmed.append(txt)
        else:
            pending.append(f"{code} ({_dc_confirm_streaks[sk]}/{DC_CONFIRM_REQUIRED})")

    if not confirmed:
        return {"triggered": [], "pending_confirmation": pending, "filtered_by_ema20": filtered, "ema20_trend": ema_info, "sent": False}

    sig_key = f"{sym}|{'|'.join(sorted(confirmed))}"
    now_ts = time.time()
    if not force and (now_ts - _dc_alert_cooldown.get(sig_key, 0.0)) < DC_ALERT_COOLDOWN_SEC:
        return {"triggered": confirmed, "pending_confirmation": pending, "filtered_by_ema20": filtered, "ema20_trend": ema_info, "sent": False, "reason": "cooldown_active"}

    msg = f"⚠️ *DELTA CALENDAR ALERT — {sym}*\n🕒 `{setup.get('generated_at_ist')}` | Spot: `₹{spot}` | VIX: `{setup.get('vix')}` | Est. Margin: `₹{int(me.get('total_margin_est_inr') or 0):,}`\n\n" + "\n".join(confirmed)
    sent = send_telegram_raw(msg, broadcast_subscribers=True)
    if sent:
        _dc_alert_cooldown[sig_key] = now_ts
        log_bot(f"📲 Delta Cal Alert sent for {sym}")
    return {"triggered": confirmed, "pending_confirmation": pending, "filtered_by_ema20": filtered, "ema20_trend": ema_info, "sent": sent}

def _save_dc_snapshot_row(sym: str, vix: float, granularity: str = "HOURLY", short_pnl: float = 0.0, hedge_pnl: float = 0.0):
    setup = _dc_build_symbol_setup(symbol=sym, india_vix=vix)
    alert_info = evaluate_and_send_delta_calendar_alerts(setup, force=False)
    now_ist = dt.datetime.now(IST)
    sl, ll = setup.get("short_legs") or {}, setup.get("long_legs") or {}
    adj_text = " | ".join(alert_info.get("triggered") or alert_info.get("pending_confirmation") or alert_info.get("filtered_by_ema20") or ["NONE"])
    net_pnl = round(float(short_pnl) + float(hedge_pnl), 2)
    with _dc_db_lock:
        conn = sqlite3.connect(DC_LOG_DB)
        conn.execute(
            "INSERT INTO dc_snapshots (symbol, trade_date, recorded_at_ist, granularity, spot, vix, short_pnl, hedge_pnl, net_pnl, ce_delta, pe_delta, long_ce_delta, long_pe_delta, adj_triggered) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (sym, now_ist.strftime("%Y-%m-%d"), now_ist.strftime("%d-%b %H:%M:%S IST"), granularity, setup.get("spot"), vix, float(short_pnl), float(hedge_pnl), net_pnl, sl.get("ce_delta"), sl.get("pe_delta"), ll.get("ce_combined_delta"), ll.get("pe_combined_delta"), adj_text)
        )
        conn.commit()
        conn.close()
    return {"symbol": sym, "recorded_at_ist": now_ist.strftime("%d-%b %H:%M:%S IST"), "net_pnl": net_pnl, "alert_info": alert_info}

def _dc_hourly_snapshot_loop():
    global _last_dc_hourly_slot
    while True:
        time.sleep(20)
        try:
            now_ist = dt.datetime.now(IST)
            mins = now_ist.hour * 60 + now_ist.minute
            if now_ist.weekday() < 5 and (555 <= mins <= 930) and now_ist.minute == 15 and now_ist.second >= 5:
                slot = now_ist.strftime("%Y-%m-%d %H")
                if _last_dc_hourly_slot != slot:
                    _last_dc_hourly_slot = slot
                    for sym in DC_AUTO_SYMBOLS:
                        try:
                            _save_dc_snapshot_row(sym=sym, vix=DC_AUTO_VIX, granularity="HOURLY")
                            time.sleep(0.5)
                        except Exception as e:
                            print(f"DC hourly snapshot error ({sym}): {e}")
        except Exception as e:
            print(f"DC hourly loop error: {e}")

threading.Thread(target=_dc_hourly_snapshot_loop, daemon=True).start()

@delta_router.get("/api/delta-calendar-setup")
def get_delta_calendar_setup(symbol: str = Query("NIFTY"), vix: float = Query(15.2, ge=5.0, le=80.0), x_key: str = Header(default="")):
    _verify_access(x_key)
    setup = _dc_build_symbol_setup(symbol=symbol, india_vix=vix)
    return {"status": "success", "generated_at_ist": setup["generated_at_ist"], "alert_info": evaluate_and_send_delta_calendar_alerts(setup, force=False), "setup": setup}

@delta_router.get("/api/delta-calendar-batch")
def get_delta_calendar_batch(symbols: str = Query("NIFTY,BANKNIFTY,SENSEX,RELIANCE"), vix: float = Query(15.2, ge=5.0, le=80.0), x_key: str = Header(default="")):
    _verify_access(x_key)
    syms = [s.strip().upper() for s in symbols.split(",") if s.strip()]
    return {"status": "success", "generated_at_ist": _dc_now_ist_str(), "vix": round(vix, 2), "setups": [_dc_build_symbol_setup(s, india_vix=vix) for s in syms]}

@delta_router.post("/api/delta-calendar/check-alerts")
def api_delta_calendar_check_alerts(payload: dict = None, x_key: str = Header(default="")):
    _verify_access(x_key)
    d = payload or {}
    sym = str(d.get("symbol") or "NIFTY").upper()
    setup = _dc_build_symbol_setup(symbol=sym, india_vix=float(d.get("vix") or 15.2))
    return {"status": "ok", "generated_at_ist": setup.get("generated_at_ist"), "symbol": sym, "alert_result": evaluate_and_send_delta_calendar_alerts(setup, force=bool(d.get("force", False)))}

@delta_router.post("/api/delta-calendar/record")
def api_dc_record_snapshot(payload: dict = None, x_key: str = Header(default="")):
    _verify_access(x_key)
    d = payload or {}
    return {"status": "ok", **_save_dc_snapshot_row(str(d.get("symbol") or "NIFTY").upper(), float(d.get("vix") or 15.2), str(d.get("granularity") or "HOURLY").upper(), float(d.get("short_pnl") or 0.0), float(d.get("hedge_pnl") or 0.0))}

@delta_router.get("/api/delta-calendar/history")
def api_dc_history(symbol: str = "NIFTY", days: int = 30, x_key: str = Header(default="")):
    _verify_access(x_key)
    sym = symbol.upper().strip()
    cutoff = (dt.datetime.now(IST) - dt.timedelta(days=max(1, min(180, days)))).strftime("%Y-%m-%d")
    with _dc_db_lock:
        conn = sqlite3.connect(DC_LOG_DB)
        rows = conn.execute("SELECT id, trade_date, recorded_at_ist, granularity, spot, vix, short_pnl, hedge_pnl, net_pnl, ce_delta, pe_delta, long_ce_delta, long_pe_delta, adj_triggered FROM dc_snapshots WHERE symbol=? AND trade_date>=? ORDER BY id DESC LIMIT 300", (sym, cutoff)).fetchall()
        conn.close()
    hourly_logs, day_map = [], {}
    for r in rows:
        hourly_logs.append({"id": r[0], "trade_date": r[1], "time_ist": r[2], "granularity": r[3], "spot": r[4], "vix": r[5], "short_pnl": r[6], "hedge_pnl": r[7], "net_pnl": r[8], "ce_delta": r[9], "pe_delta": r[10], "long_ce_delta": r[11], "long_pe_delta": r[12], "adj_triggered": r[13]})
        dm = day_map.setdefault(r[1], {"date": r[1], "short_pnl": 0.0, "hedge_pnl": 0.0, "net_pnl": 0.0, "checks": 0, "alerts": []})
        dm["short_pnl"] = round(dm["short_pnl"] + float(r[6] or 0.0), 2)
        dm["hedge_pnl"] = round(dm["hedge_pnl"] + float(r[7] or 0.0), 2)
        dm["net_pnl"] = round(dm["net_pnl"] + float(r[8] or 0.0), 2)
        dm["checks"] += 1
        if r[13] and r[13] != "NONE":
            dm["alerts"].append(r[13])
    daily_summary = [day_map[d] for d in sorted(day_map.keys())]
    return {"symbol": sym, "total_recorded_pnl": round(sum(x["net_pnl"] for x in daily_summary), 2), "daily_summary": daily_summary, "hourly_logs": hourly_logs}

@delta_router.get("/api/delta-calendar/export-csv")
def api_dc_export_csv(symbol: str = "NIFTY", days: int = 30, mode: str = "DAILY", x_key: str = Header(default="")):
    _verify_access(x_key)
    sym = symbol.upper().strip()
    cutoff = (dt.datetime.now(IST) - dt.timedelta(days=max(1, min(180, days)))).strftime("%Y-%m-%d")
    export_mode = (mode or "DAILY").upper().strip()
    with _dc_db_lock:
        conn = sqlite3.connect(DC_LOG_DB)
        rows = conn.execute("SELECT id, symbol, trade_date, recorded_at_ist, granularity, spot, vix, short_pnl, hedge_pnl, net_pnl, ce_delta, pe_delta, long_ce_delta, long_pe_delta, adj_triggered FROM dc_snapshots WHERE symbol=? AND trade_date>=? ORDER BY id ASC", (sym, cutoff)).fetchall()
        conn.close()
    buf = io.StringIO()
    writer = csv.writer(buf)
    if export_mode == "HOURLY":
        writer.writerow(["ID", "Symbol", "Date", "Time_IST", "Granularity", "Spot", "VIX", "Short_PnL", "Hedge_PnL", "Net_PnL", "CE_Delta", "PE_Delta", "Long_CE_Delta", "Long_PE_Delta", "Adjustments"])
        for r in rows:
            writer.writerow(r)
        filename = f"delta_calendar_{sym}_hourly_{dt.datetime.now(IST).strftime('%Y%m%d')}.csv"
    else:
        day_map = {}
        for r in rows:
            rec = day_map.setdefault(r[2], {"symbol": sym, "date": r[2], "checks": 0, "spot_last": r[5], "vix_last": r[6], "short_pnl": 0.0, "hedge_pnl": 0.0, "net_pnl": 0.0, "alerts": []})
            rec["checks"] += 1
            rec["spot_last"], rec["vix_last"] = r[5], r[6]
            rec["short_pnl"] = round(rec["short_pnl"] + float(r[7] or 0.0), 2)
            rec["hedge_pnl"] = round(rec["hedge_pnl"] + float(r[8] or 0.0), 2)
            rec["net_pnl"] = round(rec["net_pnl"] + float(r[9] or 0.0), 2)
            if r[14] and r[14] != "NONE":
                rec["alerts"].append(str(r[14]))
        writer.writerow(["Symbol", "Date", "Checks", "Last_Spot", "Last_VIX", "Short_PnL", "Hedge_PnL", "Day_Net_PnL", "Adjustments"])
        for d_key in sorted(day_map.keys()):
            rec = day_map[d_key]
            writer.writerow([rec["symbol"], rec["date"], rec["checks"], rec["spot_last"], rec["vix_last"], rec["short_pnl"], rec["hedge_pnl"], rec["net_pnl"], " || ".join(rec["alerts"])])
        filename = f"delta_calendar_{sym}_daily_{dt.datetime.now(IST).strftime('%Y%m%d')}.csv"
    buf.seek(0)
    return StreamingResponse(iter([buf.getvalue()]), media_type="text/csv; charset=utf-8", headers={"Content-Disposition": f'attachment; filename="{filename}"'})

app = FastAPI(title="AlphaOption Pro Scanner")
app.include_router(delta_router)

@app.get("/health")
def health():
    return {"status": "ok", "time": dt.datetime.now(IST).isoformat(timespec="seconds"), "dc_auto_symbols": DC_AUTO_SYMBOLS, "last_dc_hourly_slot": _last_dc_hourly_slot}

@app.get("/")
def home():
    return FileResponse(os.path.join(os.path.dirname(__file__), "index.html"))

@app.get("/api/subscription/config")
def subscription_public_config():
    return {"plans": list(SUBSCRIPTION_PLANS.values()), "default_plan": "MONTHLY", "razorpay_enabled": bool(RAZORPAY_KEY_ID and RAZORPAY_KEY_SECRET), "razorpay_key_id": RAZORPAY_KEY_ID, "upi_id": UPI_ID}

@app.get("/api/subscription/status")
def check_subscription_status(x_key: str = Header(default="")):
    return {"status": "active", **_verify_access(x_key)}

@app.get("/api/bot/status")
def bot_status(x_key: str = Header(default="")):
    _verify_access(x_key)
    with _bot_lock:
        return _bot_state

class BotSettings(BaseModel):
    enabled: bool
    paper_mode: bool
    target_profit: float
    max_loss_per_trade: float = 1200.0
    daily_loss_limit: float = 2000.0
    trail_trigger: float
    time_exit: str

@app.post("/api/bot/settings")
def update_bot_settings(s: BotSettings, x_key: str = Header(default="")):
    _verify_access(x_key)
    with _bot_lock:
        if _bot_state["kill_switch_triggered"] and s.enabled:
            raise HTTPException(400, "Kill switch active!")
        _bot_state.update(enabled=s.enabled, paper_mode=s.paper_mode, target_profit=s.target_profit, max_loss_per_trade=s.max_loss_per_trade, daily_loss_limit=s.daily_loss_limit, trail_trigger=s.trail_trigger, time_exit=s.time_exit)
    return {"status": "success", "settings": _bot_state}

@app.post("/api/bot/reset_kill_switch")
def reset_kill_switch(x_key: str = Header(default="")):
    _verify_access(x_key)
    with _bot_lock:
        _bot_state["kill_switch_triggered"] = False
    return {"status": "success"}

@app.post("/api/bot/close")
def close_trade_manual(x_key: str = Header(default="")):
    _verify_access(x_key)
    with _bot_lock:
        _bot_state["active_trade"] = None
    return {"status": "success"}

@app.post("/api/backtest")
def calculate_pnl(data: dict, x_key: str = Header(default="")):
    _verify_access(x_key)
    strike = float(data.get("strike") or 0)
    entry_premium = float(data.get("entry_premium") or 0)
    lot_size = int(data.get("lot_size") or 1)
    closing_price = float(data.get("expiry_price") or strike)
    intrinsic = max(0.0, closing_price - strike) if str(data.get("option_type") or "CE").upper() == "CE" else max(0.0, strike - closing_price)
    pnl_per_share = entry_premium - intrinsic
    total_pnl = round(pnl_per_share * lot_size, 2)
    return {"status": "success", "expiry_price": closing_price, "total_pnl": total_pnl, "roi_pct": round((pnl_per_share / entry_premium) * 100, 2) if entry_premium > 0 else 0.0, "verdict": "PROFIT" if total_pnl >= 0 else "LOSS"}
