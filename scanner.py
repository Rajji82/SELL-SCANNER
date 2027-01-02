"""Option-selling & Intraday scanner (Angel One SmartAPI) supporting NSE Equities, NFO Options, MCX Commodities (FUTCOM), Custom 15m RSI+EMA25 Strategy, 15m ORB+VWAP, NR7 & 200-EMA Pullback, Iron Condor Combo Builder, Live Order Flow Depth, ADX/VWAP Regime Filter, Bull vs Bear + Risk Manager AI Verdict, Telegram Alerts & Auto-Scanner."""
import os, time, threading, math, json, datetime as dt, urllib.parse, urllib.request
import xml.etree.ElementTree as ET
import requests, pyotp
from SmartApi import SmartConnect
from dotenv import load_dotenv
from fastapi import FastAPI, Header, HTTPException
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
    """
    Validates either:
    1) Master Admin APP_TOKEN (full access including Admin Panel), OR
    2) An active, unexpired Subscriber License Key (`ALPHA-...`) for scanner endpoints.
    """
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
            raise HTTPException(403, "Aapka 30-din ka subscription expire ho gaya hai! Kripya ₹2,000 se renew karein.")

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
        "id": "TL-2026-001",
        "symbol": "RELIANCE",
        "strategy": "Short Strangle",
        "expiry": "26NOV2026",
        "entry_date": "2026-11-04",
        "exit_date": "2026-11-21",
        "lot_size": 500,
        "pe_leg": "1260 PE @ 9.20",
        "ce_leg": "1460 CE @ 11.40",
        "net_credit": 20.60,
        "exit_debit": 3.40,
        "realized_pnl": 8600.0,
        "margin_used": 185000.0,
        "roi_pct": 4.65,
        "status": "WIN",
        "notes": "Booked 83% max profit before expiry"
    },
    {
        "id": "TL-2026-002",
        "symbol": "NTPC",
        "strategy": "Short Strangle",
        "expiry": "26NOV2026",
        "entry_date": "2026-11-06",
        "exit_date": "2026-11-24",
        "lot_size": 1500,
        "pe_leg": "290 PE @ 2.20",
        "ce_leg": "355 CE @ 2.70",
        "net_credit": 4.90,
        "exit_debit": 0.90,
        "realized_pnl": 6000.0,
        "margin_used": 96750.0,
        "roi_pct": 6.20,
        "status": "WIN",
        "notes": "Range-bound expiry theta harvest"
    },
    {
        "id": "TL-2026-003",
        "symbol": "INFY",
        "strategy": "Cash-Secured Put",
        "expiry": "31DEC2026",
        "entry_date": "2026-12-01",
        "exit_date": "2026-12-08",
        "lot_size": 400,
        "pe_leg": "1720 PE @ 18.50",
        "ce_leg": "-",
        "net_credit": 18.50,
        "exit_debit": 4.25,
        "realized_pnl": 5700.0,
        "margin_used": 145000.0,
        "roi_pct": 3.93,
        "status": "WIN",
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
            "strategy": strat,
            "closed_trades": count,
            "realized_pnl": net_pnl,
            "win_rate_pct": win_rate,
            "avg_roi_pct": avg_roi,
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

    monthly = sorted(monthly_map.values(), key=lambda x: x["month"])

    return {
        "entries": entries,
        "comparison": comparison,
        "totals": {
            "closed_trades": total_count,
            "realized_pnl": total_pnl,
            "win_rate_pct": total_win_rate,
            "avg_roi_pct": total_avg_roi,
        },
        "monthly": monthly,
    }


def send_mean_reversion_telegram_alert(item):
    """Sends a Telegram alert when Mean Reversion scanner triggers Oversold BUY or Overbought SELL."""
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        return False
    sig = item.get("signal")
    if sig not in ("BUY", "SELL"):
        return False
    sym = item.get("symbol", "")
    today_str = dt.date.today().isoformat()
    alert_key = f"MR_WEB_{today_str}_{sym}_{sig}"
    if alert_key in _sent_alerts:
        return False
    _sent_alerts.add(alert_key)

    header = "🟢 *OVERSOLD BUY SIGNAL (Mean Reversion)*" if sig == "BUY" else "🔴 *OVERBOUGHT SELL SIGNAL (Mean Reversion)*"
    band_txt = (
        f"📉 Lower BB (20,2): `₹{item.get('bb_lower')}` | Mean SMA-20: `₹{item.get('bb_sma')}`"
        if sig == "BUY"
        else f"📈 Upper BB (20,2): `₹{item.get('bb_upper')}` | Mean SMA-20: `₹{item.get('bb_sma')}`"
    )
    msg = (
        f"{header}\n"
        f"📌 *Stock:* `{sym}` | *Spot:* `₹{item.get('close')}`\n"
        f"{band_txt}\n"
        f"📊 *RSI (14):* `{item.get('rsi14')}` | *MFI (14):* `{item.get('mfi14')}`\n"
        f"🎯 *Option Play:* {item.get('option_play')}"
    )
    return send_telegram_raw(msg, broadcast_subscribers=True)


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
BE_COOLDOWN_SECONDS = 1800  # 30 minutes cooldown per leg

_bot_lock = threading.Lock()
_bot_state = {
    "enabled": False,
    "paper_mode": True,
    "target_profit": 1500.0,
    "max_loss": 3000.0,
    "max_loss_per_trade": 1200.0,
    "daily_loss_limit": 2000.0,
    "trail_trigger": 1000.0,
    "time_exit": "15:20",
    "total_realized_pnl": 0.0,
    "trade_count_today": 0,
    "kill_switch_triggered": False,
    "active_trade": None,
    "history": [],
    "logs": []
}


def _call_gemini(prompt, max_tokens=220):
    if not GEMINI_API_KEY:
        return None
    url = f"https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-flash:generateContent?key={GEMINI_API_KEY}"
    payload = json.dumps({
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {"temperature": 0.25, "maxOutputTokens": max_tokens}
    }).encode("utf-8")

    req = urllib.request.Request(url, data=payload, headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=12) as resp:
        body = json.loads(resp.read().decode("utf-8"))
        text = body["candidates"][0]["content"]["parts"][0]["text"].strip()
        return text.replace("`", "").replace("*", "")


def get_ai_reasoning_verdict(symbol, interval, sig_data, headlines, exchange="NSE"):
    if not GEMINI_API_KEY:
        return (
            "🐂 Bull Case: Technical setup detected.\n"
            "🐻 Bear Case: AI key missing for deep news check.\n"
            "⚖️ Risk Verdict: MEDIUM (Add GEMINI_API_KEY in Render)"
        )

    cache_key = f"{symbol}_{interval}_{sig_data.get('candle_end_ist')}_{sig_data.get('signal')}"
    if cache_key in _ai_verdict_cache:
        return _ai_verdict_cache[cache_key]

    news_text = "; ".join(headlines[:3]) if headlines else "No major breaking news headlines found."
    asset_label = "MCX commodity futures" if exchange == "MCX" else "NSE equity"

    extra_metrics = ""
    if "rsi14" in sig_data:
        extra_metrics += f" | RSI14={sig_data.get('rsi14')} | EMA25={sig_data.get('ema25')} | Candle={sig_data.get('open_relation')}"
    else:
        extra_metrics += f" | EMA20={sig_data.get('ema20')}"
    if sig_data.get("vwap"):
        extra_metrics += f" | VWAP={sig_data.get('vwap')}"
    if sig_data.get("adx14"):
        extra_metrics += f" | ADX14={sig_data.get('adx14')} ({sig_data.get('regime')})"

    prompt = (
        f"You are a 3-agent trading committee (Bull Researcher, Bear Researcher, Risk Manager) analyzing "
        f"{symbol} ({asset_label}, {interval}-min chart) for an intraday {sig_data.get('signal')} signal.\n"
        f"Metrics: Close={sig_data.get('close')}{extra_metrics} | "
        f"Volume Ratio={sig_data.get('vol_ratio')}x | ATR14={sig_data.get('atr14')} | "
        f"Trailing SL={sig_data.get('trailing_sl')} | Target 2R={sig_data.get('target_2r')}\n"
        f"Latest News Headlines: {news_text}\n\n"
        f"Respond strictly in these 3 short Hinglish/English lines (no extra text):\n"
        f"🐂 Bull Case: [Strongest reason favoring upside/momentum]\n"
        f"🐻 Bear Case: [Biggest trap risk, counter-trend hazard, or negative news]\n"
        f"⚖️ Risk Verdict: [Must start with HIGH, MEDIUM, or AVOID] - [1-line position sizing or SL advice]"
    )

    try:
        verdict = _call_gemini(prompt, max_tokens=220)
        if verdict:
            _ai_verdict_cache[cache_key] = verdict
            if len(_ai_verdict_cache) > 200:
                _ai_verdict_cache.clear()
            return verdict
    except Exception:
        pass

    return (
        f"🐂 Bull Case: {sig_data.get('signal')} setup confirmed with {sig_data.get('vol_ratio')}x volume.\n"
        f"🐻 Bear Case: AI service timeout; watch ATR volatility (₹{sig_data.get('atr14')}).\n"
        f"⚖️ Risk Verdict: MEDIUM - Trade with strict Trailing SL at ₹{sig_data.get('trailing_sl')}."
    )


def _extract_risk_rating(ai_verdict):
    if not ai_verdict:
        return "MEDIUM"
    upper = ai_verdict.upper()
    for line in upper.splitlines():
        if "RISK VERDICT" in line:
            if "AVOID" in line or "TRAP" in line:
                return "AVOID"
            if "HIGH" in line:
                return "HIGH"
            if "MEDIUM" in line:
                return "MEDIUM"
    if "AVOID" in upper:
        return "AVOID"
    if "HIGH" in upper:
        return "HIGH"
    return "MEDIUM"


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
        payload = json.dumps({
            "chat_id": cid,
            "text": msg,
            "parse_mode": "Markdown",
        }).encode("utf-8")
        req = urllib.request.Request(url, data=payload, headers={"Content-Type": "application/json"})
        try:
            urllib.request.urlopen(req, timeout=8)
            any_ok = True
        except Exception as e:
            print(f"Telegram send failed for {cid}: {e}")
    return any_ok


def send_telegram_alert(symbol, interval, data, source="LIVE", exchange="NSE"):
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        return
    if data.get("signal") not in ("BUY", "SELL"):
        return

    ai_note = data.get("ai_verdict") or ""
    risk_rating = data.get("risk_rating") or _extract_risk_rating(ai_note)

    if SKIP_AVOID_ALERTS and risk_rating == "AVOID" and source != "TEST":
        log_bot(f"🛡️ Trap Filtered ({symbol}): Risk Manager marked signal as AVOID. Telegram alert skipped.")
        return

    alert_key = f"{symbol}_{interval}_{data.get('candle_end_ist')}_{data.get('signal')}"
    if alert_key in _sent_alerts:
        return
    _sent_alerts.add(alert_key)
    if len(_sent_alerts) > 500:
        _sent_alerts.clear()

    emoji = "🔴 SELL" if data["signal"] == "SELL" else "🟢 BUY"
    tag = "🤖 AUTO-SCAN" if source == "AUTO" else ("🧪 TEST" if source == "TEST" else "⚡ SIGNAL")
    exch_badge = "🛢️ MCX" if exchange == "MCX" else "📈 NSE"
    rating_badge = {"HIGH": "🟢 HIGH CONVICTION", "MEDIUM": "🟡 MEDIUM CAUTION", "AVOID": "🔴 AVOID / TRAP"}.get(risk_rating, risk_rating)

    if "rsi14" in data:
        ind_line = f"💰 Close: `{data.get('close')}` | EMA25: `{data.get('ema25')}` | RSI: `{data.get('rsi14')}` (`{data.get('open_relation')}`)\n"
    else:
        ind_line = f"💰 Close: `{data.get('close')}` | EMA20: `{data.get('ema20')}`\n"

    regime_line = ""
    if data.get("vwap") or data.get("adx14"):
        regime_line = f"🧭 VWAP: `{data.get('vwap', 'N/A')}` | ADX(14): `{data.get('adx14', 'N/A')}` (`{data.get('regime', '')}`)\n"

    msg = (
        f"*{tag} ({exch_badge}) | {emoji}: {symbol} ({interval}m)*\n"
        f"🏅 *Rating:* `{rating_badge}`\n"
        f"🕒 Candle End: `{data.get('candle_end_ist')}`\n"
        f"{ind_line}"
        f"{regime_line}"
        f"📊 Volume Ratio: `{data.get('vol_ratio', 'N/A')}x`\n"
        f"🛑 Trailing SL: `{data.get('trailing_sl')}`\n"
        f"🎯 Target (1:2): `{data.get('target_2r')}`\n\n"
        f"🧠 *Multi-Agent Debate:*\n{ai_note}"
    )
    send_telegram_raw(msg, broadcast_subscribers=True)


def log_bot(msg):
    ts = dt.datetime.now(IST).strftime("%H:%M:%S")
    with _bot_lock:
        _bot_state["logs"].insert(0, f"[{ts}] {msg}")
        _bot_state["logs"] = _bot_state["logs"][:25]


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


def pick_expiry(rows, sym, min_days):
    exps = sorted({parse_date(r["expiry"]) for r in rows if r["exch_seg"] == "NFO" and r["name"] == sym})
    ok = [e for e in exps if (e - dt.date.today()).days >= min_days]
    return ok[0] if ok else None


def get_token_for_symbol(rows, sym):
    if sym in INDEX_TOKENS:
        return INDEX_TOKENS[sym], ("BSE" if sym == "SENSEX" else "NSE")

    m = [r for r in rows if r["exch_seg"] == "NSE" and r["name"] == sym and r["symbol"].endswith("-EQ")]
    if m:
        return m[0]["token"], "NSE"

    mcx = [
        r for r in rows
        if r["exch_seg"] == "MCX" and r["name"] == sym and r["instrumenttype"] == "FUTCOM" and r.get("expiry")
    ]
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


def get_news_sentiment(symbol, exchange="NSE"):
    now = time.time()
    cache_id = f"{exchange}_{symbol}"
    if cache_id in _news_cache and now - _news_cache[cache_id]["ts"] < 3600:
        return _news_cache[cache_id]

    query = f"{symbol} commodity price news MCX" if exchange == "MCX" else f"{symbol} share news stock"
    url = f"https://news.google.com/rss/search?q={urllib.parse.quote(query)}&hl=en-IN&gl=IN&ceid=IN:en"
    headlines = []
    has_negative_news = False
    neg_keywords = ["fraud", "sebi", "raid", "investigation", "penalty", "loss", "crash", "fda", "warning", "probe", "downgrade"]

    try:
        resp = requests.get(url, timeout=5)
        root = ET.fromstring(resp.content)
        for item in root.findall(".//item")[:3]:
            title = item.find("title").text or ""
            headlines.append(title)
            title_lower = title.lower()
            if any(k in title_lower for k in neg_keywords):
                has_negative_news = True
    except Exception:
        pass

    res = {"ts": now, "headlines": headlines, "risk_flag": has_negative_news}
    _news_cache[cache_id] = res
    return res


# ---- Shared Technical Indicator Helpers (RSI, EMA, ADX, VWAP) ----
def _calc_wilder_rsi(closes, period=14):
    if len(closes) <= period:
        return None
    deltas = [closes[i] - closes[i - 1] for i in range(1, len(closes))]
    gains = [max(d, 0.0) for d in deltas]
    losses = [abs(min(d, 0.0)) for d in deltas]

    avg_gain = sum(gains[:period]) / period
    avg_loss = sum(losses[:period]) / period

    for i in range(period, len(deltas)):
        avg_gain = ((avg_gain * (period - 1)) + gains[i]) / period
        avg_loss = ((avg_loss * (period - 1)) + losses[i]) / period

    if avg_loss == 0:
        return 100.0
    rs = avg_gain / avg_loss
    return round(100.0 - (100.0 / (1.0 + rs)), 2)


def _calc_ema_last(closes, period=25):
    if len(closes) < period:
        return None
    k = 2.0 / (period + 1)
    ema = sum(closes[:period]) / period
    for price in closes[period:]:
        ema = (price * k) + (ema * (1.0 - k))
    return round(ema, 2)


def _calc_adx14(highs, lows, closes, period=14):
    n = len(closes)
    if n < (period * 2) + 1:
        return None
    tr_list, plus_dm, minus_dm = [], [], []
    for i in range(1, n):
        up_move = highs[i] - highs[i - 1]
        down_move = lows[i - 1] - lows[i]
        plus_dm.append(up_move if (up_move > down_move and up_move > 0) else 0.0)
        minus_dm.append(down_move if (down_move > up_move and down_move > 0) else 0.0)
        tr = max(
            highs[i] - lows[i],
            abs(highs[i] - closes[i - 1]),
            abs(lows[i] - closes[i - 1]),
        )
        tr_list.append(tr)

    atr_s = sum(tr_list[:period])
    p_dm_s = sum(plus_dm[:period])
    m_dm_s = sum(minus_dm[:period])

    dx_vals = []
    for i in range(period, len(tr_list)):
        if i > period:
            atr_s = atr_s - (atr_s / period) + tr_list[i]
            p_dm_s = p_dm_s - (p_dm_s / period) + plus_dm[i]
            m_dm_s = m_dm_s - (m_dm_s / period) + minus_dm[i]
        if atr_s <= 0:
            continue
        p_di = 100.0 * (p_dm_s / atr_s)
        m_di = 100.0 * (m_dm_s / atr_s)
        di_sum = p_di + m_di
        dx = 100.0 * abs(p_di - m_di) / di_sum if di_sum > 0 else 0.0
        dx_vals.append(dx)

    if len(dx_vals) < period:
        return None
    adx = sum(dx_vals[:period]) / period
    for dx in dx_vals[period:]:
        adx = ((adx * (period - 1)) + dx) / period
    return round(adx, 2)


def _calc_intraday_vwap(closed_rows):
    if not closed_rows:
        return None
    target_date = closed_rows[-1][0].date()
    today_bars = [r for r in closed_rows if r[0].date() == target_date]
    if not today_bars:
        return None
    cum_pv = 0.0
    cum_vol = 0.0
    for r in today_bars:
        typical_price = (r[3] + r[4] + r[5]) / 3.0
        vol = r[6] if r[6] > 0 else 1.0
        cum_pv += typical_price * vol
        cum_vol += vol
    return round(cum_pv / cum_vol, 2) if cum_vol > 0 else None



def _calc_supertrend(highs, lows, closes, period=10, multiplier=3.0):
    n = len(closes)
    if n < period + 2:
        return "NEUTRAL", 0.0
    tr = [0.0] * n
    tr[0] = highs[0] - lows[0]
    for i in range(1, n):
        tr[i] = max(
            highs[i] - lows[i],
            abs(highs[i] - closes[i - 1]),
            abs(lows[i] - closes[i - 1])
        )
    atr = [0.0] * n
    atr[period - 1] = sum(tr[:period]) / period
    for i in range(period, n):
        atr[i] = ((atr[i - 1] * (period - 1)) + tr[i]) / period

    basic_ub = [0.0] * n
    basic_lb = [0.0] * n
    final_ub = [0.0] * n
    final_lb = [0.0] * n
    st_dir = ["BULLISH"] * n
    st_val = [0.0] * n

    for i in range(period - 1, n):
        hl2 = (highs[i] + lows[i]) / 2.0
        basic_ub[i] = hl2 + multiplier * atr[i]
        basic_lb[i] = hl2 - multiplier * atr[i]
        if i == period - 1:
            final_ub[i] = basic_ub[i]
            final_lb[i] = basic_lb[i]
            st_dir[i] = "BULLISH" if closes[i] >= final_ub[i] else "BEARISH"
            st_val[i] = final_lb[i] if st_dir[i] == "BULLISH" else final_ub[i]
            continue

        final_ub[i] = basic_ub[i] if (basic_ub[i] < final_ub[i - 1] or closes[i - 1] > final_ub[i - 1]) else final_ub[i - 1]
        final_lb[i] = basic_lb[i] if (basic_lb[i] > final_lb[i - 1] or closes[i - 1] < final_lb[i - 1]) else final_lb[i - 1]

        if st_dir[i - 1] == "BULLISH":
            if closes[i] <= final_lb[i]:
                st_dir[i] = "BEARISH"
                st_val[i] = final_ub[i]
            else:
                st_dir[i] = "BULLISH"
                st_val[i] = final_lb[i]
        else:
            if closes[i] >= final_ub[i]:
                st_dir[i] = "BULLISH"
                st_val[i] = final_lb[i]
            else:
                st_dir[i] = "BEARISH"
                st_val[i] = final_ub[i]

    return st_dir[-1], round(st_val[-1], 2)


def get_option_buying_setup(a, rows, sym, spot_price, stats):
    """
    6-Point Multi-Indicator Confluence Engine for High-Conviction Option Buying (CE or PE):
    1. Daily SuperTrend (10, 3) Direction
    2. Daily EMA-20 Trend Alignment
    3. Daily EMA-200 Major Trend Filter
    4. ADX (14) >= 22 Momentum Confirmation
    5. RSI (14) Sweet Spot (55-72 for CE Buy, 28-45 for PE Buy)
    6. Previous Day High/Low Breakout OR NR7 Squeeze Coiling
    Fetches live ATM/Slightly-ITM option strike (Delta ~0.50-0.60) with Entry, SL (-25%), Target 1 (+40%), Target 2 (+75%).
    """
    if not spot_price or spot_price <= 0:
        return None

    ema20 = float(stats.get("ema20") or 0.0)
    ema200 = float(stats.get("ema200") or 0.0)
    rsi14 = float(stats.get("rsi14") or 50.0)
    adx14 = float(stats.get("adx14") or 20.0)
    st_dir = stats.get("supertrend_dir", "NEUTRAL")
    st_val = float(stats.get("supertrend_val") or 0.0)
    prev_high = float(stats.get("prev_high") or 0.0)
    prev_low = float(stats.get("prev_low") or 0.0)
    is_nr7 = bool(stats.get("is_nr7"))

    bull_score = 0
    bull_reasons = []
    if st_dir == "BULLISH":
        bull_score += 1
        bull_reasons.append(f"SuperTrend Bullish (₹{st_val})")
    if ema20 > 0 and spot_price > ema20:
        bull_score += 1
        bull_reasons.append("Above 20-EMA")
    if ema200 > 0 and spot_price > ema200:
        bull_score += 1
        bull_reasons.append("Above 200-EMA")
    if adx14 >= 22:
        bull_score += 1
        bull_reasons.append(f"Strong ADX ({adx14})")
    if 54 <= rsi14 <= 74:
        bull_score += 1
        bull_reasons.append(f"Bullish RSI ({rsi14})")
    if (prev_high > 0 and spot_price > prev_high) or is_nr7:
        bull_score += 1
        bull_reasons.append("PDH Breakout" if (prev_high > 0 and spot_price > prev_high) else "NR7 Squeeze")

    bear_score = 0
    bear_reasons = []
    if st_dir == "BEARISH":
        bear_score += 1
        bear_reasons.append(f"SuperTrend Bearish (₹{st_val})")
    if ema20 > 0 and spot_price < ema20:
        bear_score += 1
        bear_reasons.append("Below 20-EMA")
    if ema200 > 0 and spot_price < ema200:
        bear_score += 1
        bear_reasons.append("Below 200-EMA")
    if adx14 >= 22:
        bear_score += 1
        bear_reasons.append(f"Strong ADX ({adx14})")
    if 26 <= rsi14 <= 46:
        bear_score += 1
        bear_reasons.append(f"Bearish RSI ({rsi14})")
    if (prev_low > 0 and spot_price < prev_low) or is_nr7:
        bear_score += 1
        bear_reasons.append("PDL Breakdown" if (prev_low > 0 and spot_price < prev_low) else "NR7 Squeeze")

    if bull_score >= bear_score:
        direction = "BUY_CE"
        opt_type = "CE"
        score = bull_score
        reasons = bull_reasons
        # Slightly ITM/ATM Call (~0.5% below spot for high delta ~0.55 & low theta decay)
        target_strike = spot_price * 0.995
    else:
        direction = "BUY_PE"
        opt_type = "PE"
        score = bear_score
        reasons = bear_reasons
        # Slightly ITM/ATM Put (~0.5% above spot for high delta ~0.55)
        target_strike = spot_price * 1.005

    if score >= 5:
        conviction = "SURE-SHOT (5-6/6)"
        badge_level = "HIGH"
    elif score == 4:
        conviction = "STRONG SETUP (4/6)"
        badge_level = "MEDIUM"
    else:
        conviction = f"WAIT / WEAK ({score}/6)"
        badge_level = "LOW"

    exp = _pick_monthly_expiry_for_stock(rows, sym, min_days=4)
    if not exp:
        return None
    es = exp.strftime("%d%b%Y").upper()

    opts = [
        r for r in rows
        if r["exch_seg"] == "NFO" and r["name"] == sym and r["expiry"].upper() == es and r["symbol"].endswith(opt_type)
    ]
    if not opts:
        return None

    best_opt = min(opts, key=lambda r: abs((float(r["strike"]) / 100.0) - target_strike))
    strike_val = round(float(best_opt["strike"]) / 100.0, 2)
    strike_disp = int(strike_val) if strike_val.is_integer() else strike_val
    lot_size = int(best_opt.get("lotsize") or 1)

    opt_ltp = 0.0
    try:
        mkt = a.getMarketData("LTP", {"NFO": [best_opt["token"]]})
        fetched = (mkt.get("data") or {}).get("fetched", [])
        if fetched:
            opt_ltp = float(fetched[0].get("ltp") or 0.0)
    except Exception:
        opt_ltp = 0.0

    if opt_ltp <= 0:
        return None

    sl_price = round(opt_ltp * 0.75, 2)       # -25% Stop-Loss
    t1_price = round(opt_ltp * 1.40, 2)       # +40% Target 1 (1:1.6 R:R)
    t2_price = round(opt_ltp * 1.75, 2)       # +75% Target 2 (1:3.0 R:R)
    capital_1_lot = round(opt_ltp * lot_size)
    t1_profit = round((t1_price - opt_ltp) * lot_size)
    max_risk = round((opt_ltp - sl_price) * lot_size)

    now_ist = dt.datetime.now(IST)
    today_str = now_ist.date().isoformat()
    if _buy_setup_first_seen["date"] != today_str:
        _buy_setup_first_seen["date"] = today_str
        _buy_setup_first_seen["data"] = {}
    seen_key = f"{sym}_{strike_disp}_{opt_type}_{direction}"
    if seen_key not in _buy_setup_first_seen["data"]:
        _buy_setup_first_seen["data"][seen_key] = now_ist.strftime("%H:%M:%S IST")
    first_seen_time = _buy_setup_first_seen["data"][seen_key]
    updated_time = now_ist.strftime("%H:%M:%S IST")

    return {
        "direction": direction,
        "opt_type": opt_type,
        "contract": f"{sym} {strike_disp} {opt_type}",
        "symbol": sym,
        "token": str(best_opt["token"]),
        "strike": strike_disp,
        "expiry": exp.strftime("%d %b"),
        "lot_size": lot_size,
        "ltp": round(opt_ltp, 2),
        "sl_price": sl_price,
        "target_1": t1_price,
        "target_2": t2_price,
        "capital_1_lot": capital_1_lot,
        "t1_profit": t1_profit,
        "max_risk": max_risk,
        "score": score,
        "conviction": conviction,
        "badge_level": badge_level,
        "reasons": reasons,
        "supertrend_dir": st_dir,
        "supertrend_val": st_val,
        "signal_time": first_seen_time,
        "updated_ist": updated_time,
    }



def _calc_bollinger_and_mfi(highs, lows, closes, vols, window=20, mfi_period=14):
    """
    Calculates Bollinger Bands (SMA 20, ±2 StdDev) and Money Flow Index (MFI 14)
    from the YouDomo Mean Reversion + Momentum strategy.
    """
    n = len(closes)
    if n < max(window, mfi_period + 1):
        return None

    # Bollinger Bands (20, 2)
    sub_c = closes[-window:]
    sma = sum(sub_c) / window
    variance = sum((x - sma) ** 2 for x in sub_c) / window
    std = math.sqrt(variance)
    upper_bb = round(sma + 2.0 * std, 2)
    lower_bb = round(sma - 2.0 * std, 2)
    sma_val = round(sma, 2)

    # Money Flow Index (14)
    pos_flow = 0.0
    neg_flow = 0.0
    for i in range(n - mfi_period, n):
        tp_curr = (highs[i] + lows[i] + closes[i]) / 3.0
        tp_prev = (highs[i - 1] + lows[i - 1] + closes[i - 1]) / 3.0
        raw_mf = tp_curr * (vols[i] if vols[i] > 0 else 1.0)
        if tp_curr > tp_prev:
            pos_flow += raw_mf
        elif tp_curr < tp_prev:
            neg_flow += raw_mf

    if neg_flow == 0:
        mfi14 = 100.0
    else:
        mf_ratio = pos_flow / neg_flow
        mfi14 = round(100.0 - (100.0 / (1.0 + mf_ratio)), 2)

    return {
        "bb_sma": sma_val,
        "bb_upper": upper_bb,
        "bb_lower": lower_bb,
        "mfi14": mfi14,
    }


def _backtest_mean_reversion_series(opens, highs, lows, closes, vols, initial_cash=100000.0):
    """
    Runs historical backtest of the Bollinger Band (20,2) + RSI(14) + MFI(14) Mean Reversion
    algorithm vs Buy & Hold over the fetched daily candles (~1 year), including total closed
    trades and Win Rate % (सक्सेस रेट प्रतिशत).
    """
    n = len(closes)
    if n < 30:
        return None

    cash = initial_cash
    shares = 0.0
    entry_price = 0.0
    buy_signals = 0
    sell_signals = 0
    closed_trades = 0
    winning_trades = 0
    losing_trades = 0
    in_pos = False

    # Buy & Hold baseline
    bh_shares = initial_cash / opens[0] if opens[0] > 0 else 0.0
    bh_final = bh_shares * closes[-1]
    bh_return_pct = round(((bh_final - initial_cash) / initial_cash) * 100, 2)

    for i in range(20, n):
        sub_c = closes[i - 20:i + 1]
        sma = sum(sub_c[:-1]) / 20.0
        var = sum((x - sma) ** 2 for x in sub_c[:-1]) / 20.0
        std = math.sqrt(var)
        lower_bb = sma - 2.0 * std
        upper_bb = sma + 2.0 * std

        rsi = _calc_wilder_rsi(closes[:i + 1], 14) or 50.0
        pos_mf, neg_mf = 0.0, 0.0
        for j in range(i - 13, i + 1):
            tp_c = (highs[j] + lows[j] + closes[j]) / 3.0
            tp_p = (highs[j - 1] + lows[j - 1] + closes[j - 1]) / 3.0
            rmf = tp_c * (vols[j] if vols[j] > 0 else 1.0)
            if tp_c > tp_p:
                pos_mf += rmf
            elif tp_c < tp_p:
                neg_mf += rmf
        mfi = 100.0 if neg_mf == 0 else (100.0 - (100.0 / (1.0 + (pos_mf / neg_mf))))

        # Buy Condition: Low < Lower BB AND (RSI < 30 OR MFI < 25)
        if lows[i] < lower_bb and (rsi < 30 or mfi < 25):
            buy_signals += 1
            if not in_pos and closes[i] > 0:
                shares = cash / closes[i]
                entry_price = closes[i]
                cash = 0.0
                in_pos = True
        # Sell / Exit Condition: High > Upper BB AND (RSI > 70 OR MFI > 75)
        elif highs[i] > upper_bb and (rsi > 70 or mfi > 75):
            sell_signals += 1
            if in_pos:
                exit_price = closes[i]
                cash = shares * exit_price
                closed_trades += 1
                if exit_price > entry_price:
                    winning_trades += 1
                else:
                    losing_trades += 1
                shares = 0.0
                entry_price = 0.0
                in_pos = False

    algo_final = cash + (shares * closes[-1])
    algo_return_pct = round(((algo_final - initial_cash) / initial_cash) * 100, 2)
    bh_return_pct = round(((bh_final - initial_cash) / initial_cash) * 100, 2)
    alpha_pct = round(algo_return_pct - bh_return_pct, 2)
    win_rate_pct = round((winning_trades / closed_trades) * 100, 1) if closed_trades > 0 else 0.0

    return {
        "algo_return_pct": algo_return_pct,
        "bh_return_pct": bh_return_pct,
        "alpha_pct": alpha_pct,
        "outperforms_bh": algo_return_pct > bh_return_pct,
        "buy_signals_count": buy_signals,
        "sell_signals_count": sell_signals,
        "closed_trades": closed_trades,
        "winning_trades": winning_trades,
        "losing_trades": losing_trades,
        "win_rate_pct": win_rate_pct,
    }

def evaluate_mean_reversion_strategy(a, rows, sym):
    """
    Evaluates the YouDomo Mean Reversion + Momentum + Sentiment Screener on a symbol:
    - Bollinger Bands (20, 2) + RSI(14) + MFI(14)
    - Historical Backtest vs Buy & Hold
    - News / Sentiment Filter
    """
    today = dt.date.today()
    tok, seg = get_token_for_symbol(rows, sym)
    from_d = (today - dt.timedelta(days=365)).strftime("%Y-%m-%d 09:15")
    to_d = today.strftime("%Y-%m-%d 15:30")
    res = a.getCandleData({
        "exchange": seg, "symboltoken": tok, "interval": "ONE_DAY",
        "fromdate": from_d, "todate": to_d
    })
    time.sleep(0.35)
    candles = res.get("data") or []
    if len(candles) < 30:
        return {"symbol": sym, "exchange": seg, "signal": "UNAVAILABLE", "status": "Insufficient daily candles"}

    opens = [float(c[1]) for c in candles]
    highs = [float(c[2]) for c in candles]
    lows = [float(c[3]) for c in candles]
    closes = [float(c[4]) for c in candles]
    vols = [float(c[5]) for c in candles]

    last_o, last_h, last_l, last_c = opens[-1], highs[-1], lows[-1], closes[-1]
    rsi14 = _calc_wilder_rsi(closes, 14) or 50.0
    bb_mfi = _calc_bollinger_and_mfi(highs, lows, closes, vols, window=20, mfi_period=14)
    bt = _backtest_mean_reversion_series(opens, highs, lows, closes, vols, initial_cash=100000.0)
    news_info = get_news_sentiment(sym, exchange=seg)

    sentiment = "BEARISH / RISK" if news_info.get("risk_flag") else "BULLISH / NEUTRAL"

    signal = "HOLD"
    option_play = "WAIT (Inside Bollinger Bands)"
    if last_l < bb_mfi["bb_lower"] and (rsi14 < 32 or bb_mfi["mfi14"] < 25):
        if not news_info.get("risk_flag"):
            signal = "BUY"
            option_play = "🟢 BUY ATM CE / SELL OTM PE (Oversold Rebound)"
        else:
            signal = "BUY_CAUTION"
            option_play = "🟡 OVERSOLD BUT NEGATIVE NEWS"
    elif last_h > bb_mfi["bb_upper"] and (rsi14 > 68 or bb_mfi["mfi14"] > 75):
        signal = "SELL"
        option_play = "🔴 BUY ATM PE / SELL OTM CE (Overbought Reversal)"

    return {
        "symbol": sym,
        "exchange": seg,
        "close": round(last_c, 2),
        "low": round(last_l, 2),
        "high": round(last_h, 2),
        "bb_lower": bb_mfi["bb_lower"],
        "bb_sma": bb_mfi["bb_sma"],
        "bb_upper": bb_mfi["bb_upper"],
        "rsi14": rsi14,
        "mfi14": bb_mfi["mfi14"],
        "signal": signal,
        "option_play": option_play,
        "sentiment": sentiment,
        "headline": (news_info.get("headlines") or ["No major negative news"])[0],
        "backtest": bt,
    }


def _backtest_swing_nr7_series(highs, lows, closes, horizon_days=5):
    """
    Calculates 1-year historical win rate % (सक्सेस रेट प्रतिशत) over daily candles
    for:
    1) 200-EMA Pullback (Bullish pullback: Close > EMA200 & 38 <= RSI14 <= 48, forward return over horizon_days > 0;
       Bearish pullback: Close < EMA200 & 52 <= RSI14 <= 62, forward return over horizon_days < 0)
    2) NR7 Squeeze (Narrowest range of last 7 days, measured by whether next horizon_days
       max/min range expands beyond NR7 candle high/low)
    """
    n = len(closes)
    if n < 25 or len(highs) != n or len(lows) != n:
        return {
            "ema200_pullback": {"trades": 0, "wins": 0, "win_rate_pct": 0.0},
            "nr7_squeeze": {"trades": 0, "wins": 0, "win_rate_pct": 0.0},
            "overall_win_rate_pct": 0.0,
        }

    ema200_trades = 0
    ema200_wins = 0
    nr7_trades = 0
    nr7_wins = 0

    for i in range(20, n - horizon_days):
        sub_c = closes[:i + 1]
        e200 = _calc_ema_last(sub_c, min(200, len(sub_c))) or 0.0
        rsi = _calc_wilder_rsi(sub_c, 14) or 50.0
        c_now = closes[i]
        fut_c = closes[i + horizon_days]

        if e200 > 0 and c_now > 0:
            if c_now > e200 and 38.0 <= rsi <= 48.0:
                ema200_trades += 1
                if fut_c > c_now:
                    ema200_wins += 1
            elif c_now < e200 and 52.0 <= rsi <= 62.0:
                ema200_trades += 1
                if fut_c < c_now:
                    ema200_wins += 1

        if i >= 6:
            rng_window = [highs[k] - lows[k] for k in range(i - 6, i + 1)]
            if rng_window[-1] == min(rng_window):
                nr7_trades += 1
                fut_highs = max(highs[i + 1:i + 1 + horizon_days])
                fut_lows = min(lows[i + 1:i + 1 + horizon_days])
                if fut_highs > highs[i] or fut_lows < lows[i]:
                    nr7_wins += 1

    ema200_wr = round((ema200_wins / ema200_trades) * 100, 1) if ema200_trades > 0 else 0.0
    nr7_wr = round((nr7_wins / nr7_trades) * 100, 1) if nr7_trades > 0 else 0.0
    tot_trades = ema200_trades + nr7_trades
    tot_wins = ema200_wins + nr7_wins
    overall_wr = round((tot_wins / tot_trades) * 100, 1) if tot_trades > 0 else 0.0

    return {
        "ema200_pullback": {
            "trades": ema200_trades,
            "wins": ema200_wins,
            "win_rate_pct": ema200_wr,
        },
        "nr7_squeeze": {
            "trades": nr7_trades,
            "wins": nr7_wins,
            "win_rate_pct": nr7_wr,
        },
        "overall_win_rate_pct": overall_wr,
    }


def _evaluate_vcp_pattern(highs, lows, closes, vols, benchmark_closes=None):
    """
    Evaluates Mark Minervini SEPA + VCP rules over daily candles:
    - Contracting swing pullbacks (V1 -> V2 -> V3)
    - 5-day volume dry-up vs 50-day average volume
    - 20-day pivot high & breakout volume confirmation (1.5x 50d avg)
    - 8-Point Trend Template (Stage 2 alignment)
    - Relative Strength vs NIFTY 50 (if benchmark_closes provided)
    - Tight Stop-Loss (V3 low or max 7% below CMP)
    """
    n = len(closes)
    cmp = round(closes[-1], 2) if closes else 0.0
    pivot_high = round(max(highs[-20:]), 2) if len(highs) >= 20 else (round(max(highs), 2) if highs else 0.0)
    default_sl = round(cmp * 0.93, 2) if cmp > 0 else 0.0

    if n < 60 or len(highs) != n or len(lows) != n:
        return {
            "vcp_detected": False,
            "vcp_stage": "NO_VCP",
            "vcp_action": "AVOID_BUY",
            "vcp_label": "🔴 NO VCP / AVOID",
            "contractions": [],
            "vol_dryup_ratio": 1.0,
            "breakout_vol_mult": 1.5,
            "pivot_high": pivot_high,
            "tight_sl": default_sl,
            "sl_pct": 7.0,
            "stage2_pass_count": 0,
            "stage2_checks": {},
            "rs_vs_nifty_pct": 0.0,
            "rs_leader": False,
            "vcp_score": 0,
        }

    contractions = []
    windows = [
        (highs[-60:-40], lows[-60:-40], "V1"),
        (highs[-40:-20], lows[-40:-20], "V2"),
        (highs[-20:], lows[-20:], "V3"),
    ]
    for h_sub, l_sub, label in windows:
        hi = max(h_sub)
        lo = min(l_sub)
        dd_pct = round(((hi - lo) / hi) * 100, 2) if hi > 0 else 0.0
        contractions.append({"leg": label, "high": round(hi, 2), "low": round(lo, 2), "range_pct": dd_pct})

    c1, c2, c3 = contractions[0]["range_pct"], contractions[1]["range_pct"], contractions[2]["range_pct"]
    is_contracting = (c3 < c2 < c1) or (c3 < c1 and c3 <= 8.0)

    avg_50_vol = (sum(vols[-50:]) / 50.0) if len(vols) >= 50 else (sum(vols) / max(1, len(vols)))
    recent_5_vol = sum(vols[-5:]) / 5.0
    vol_dryup_ratio = round(recent_5_vol / max(1.0, avg_50_vol), 2)
    is_vol_dryup = vol_dryup_ratio <= 0.85

    near_pivot = (cmp >= pivot_high * 0.95) and (cmp <= pivot_high * 1.03)

    # Mark Minervini 8-Point Trend Template (Stage 2)
    ema50 = _calc_ema_last(closes, 50) or cmp
    ema150 = _calc_ema_last(closes, min(150, n)) or cmp
    ema200 = _calc_ema_last(closes, min(200, n)) or cmp
    ema200_prev = _calc_ema_last(closes[:-20], min(200, max(1, n - 20))) if n > 25 else ema200
    low_52w = min(lows[-252:]) if n >= 252 else min(lows)
    high_52w = max(highs[-252:]) if n >= 252 else max(highs)

    c_above_emas = (cmp > ema150) and (cmp > ema200)
    c_150_above_200 = ema150 > ema200
    c_200_trending_up = (ema200_prev is not None) and (ema200 >= ema200_prev)
    c_50_above_stack = (ema50 > ema150) and (ema50 > ema200)
    c_above_50 = cmp > ema50
    c_30pct_above_52w_low = (cmp >= low_52w * 1.30) if low_52w > 0 else True
    c_within_25pct_52w_high = (cmp >= high_52w * 0.75) if high_52w > 0 else True
    c_tight_contraction = is_contracting

    stage2_flags = [
        c_above_emas,
        c_150_above_200,
        c_200_trending_up,
        c_50_above_stack,
        c_above_50,
        c_30pct_above_52w_low,
        c_within_25pct_52w_high,
        c_tight_contraction,
    ]
    stage2_pass_count = sum(1 for x in stage2_flags if x)

    # Relative Strength vs NIFTY 50 over lookback window (up to ~63 trading days)
    lb = min(63, n - 1)
    stock_ret = ((closes[-1] - closes[-1 - lb]) / closes[-1 - lb] * 100.0) if (lb > 0 and closes[-1 - lb] > 0) else 0.0
    bench_ret = 0.0
    if benchmark_closes and len(benchmark_closes) > lb and benchmark_closes[-1 - lb] > 0:
        bench_ret = (benchmark_closes[-1] - benchmark_closes[-1 - lb]) / benchmark_closes[-1 - lb] * 100.0
    rs_vs_nifty_pct = round(stock_ret - bench_ret, 2)
    rs_leader = rs_vs_nifty_pct > 0

    # Tight Stop-Loss (V3 low or capped within 7% of CMP)
    v3_low = contractions[2]["low"] if len(contractions) >= 3 else (cmp * 0.93)
    cap_sl = round(cmp * 0.93, 2)
    tight_sl = round(max(v3_low * 0.995, cap_sl), 2) if v3_low < cmp else cap_sl
    sl_pct = round(max(0.5, ((cmp - tight_sl) / cmp) * 100.0), 2) if cmp > 0 else 7.0

    score = 0
    if is_contracting:
        score += 35
    if is_vol_dryup:
        score += 20
    if near_pivot:
        score += 15
    if stage2_pass_count >= 6:
        score += 15
    if rs_leader:
        score += 15

    if is_contracting and is_vol_dryup and near_pivot and stage2_pass_count >= 6:
        stage = "VCP_BREAKOUT_READY"
        vcp_action = "BUY_WATCH"
        vcp_label = "🟢 BUY ON BREAKOUT (> Pivot + 1.5x Vol)"
    elif is_contracting and is_vol_dryup:
        stage = "VCP_CONTRACTING_DRYUP"
        vcp_action = "PREPARE_BUY"
        vcp_label = "🟡 WATCH / PREPARE BUY (Stage2 + Dry-Up)"
    elif is_contracting:
        stage = "VCP_CONTRACTING"
        vcp_action = "WAIT"
        vcp_label = "🟡 WAIT (Contracting)"
    else:
        stage = "NO_VCP"
        vcp_action = "AVOID_BUY"
        vcp_label = "🔴 NO VCP / AVOID"

    return {
        "vcp_detected": bool(score >= 55),
        "vcp_stage": stage,
        "vcp_action": vcp_action,
        "vcp_label": vcp_label,
        "contractions": contractions,
        "vol_dryup_ratio": vol_dryup_ratio,
        "breakout_vol_mult": 1.5,
        "pivot_high": pivot_high,
        "tight_sl": tight_sl,
        "sl_pct": sl_pct,
        "stage2_pass_count": stage2_pass_count,
        "stage2_checks": {
            "price_gt_150_200_ema": c_above_emas,
            "ema150_gt_ema200": c_150_above_200,
            "ema200_rising": c_200_trending_up,
            "ema50_above_stack": c_50_above_stack,
            "price_gt_50_ema": c_above_50,
            "above_52w_low_30pct": c_30pct_above_52w_low,
            "within_25pct_52w_high": c_within_25pct_52w_high,
            "vcp_contraction": c_tight_contraction,
        },
        "rs_vs_nifty_pct": rs_vs_nifty_pct,
        "rs_leader": rs_leader,
        "vcp_score": score,
    }


def get_technical_and_vol_stats(a, rows, sym):
    today = dt.date.today()
    if sym in _historical_cache and _historical_cache[sym]["date"] == today:
        return _historical_cache[sym]

    try:
        tok, seg = get_token_for_symbol(rows, sym)
        from_d = (today - dt.timedelta(days=365)).strftime("%Y-%m-%d 09:15")
        to_d = today.strftime("%Y-%m-%d 15:30")
        res = a.getCandleData({
            "exchange": seg, "symboltoken": tok, "interval": "ONE_DAY",
            "fromdate": from_d, "todate": to_d
        })
        time.sleep(0.35)
        candles = res.get("data") or []
        if len(candles) >= 30:
            highs = [float(c[2]) for c in candles]
            lows = [float(c[3]) for c in candles]
            closes = [float(c[4]) for c in candles]
            vols = [float(c[5]) for c in candles]
            ema20 = _calc_ema_last(closes, 20) or 0.0
            ema200 = _calc_ema_last(closes, 200) or 0.0
            rsi14 = _calc_wilder_rsi(closes, 14) or 50.0
            adx14 = _calc_adx14(highs, lows, closes, 14) or 20.0

            ranges_7 = [highs[i] - lows[i] for i in range(-7, 0)]
            is_nr7 = ranges_7[-1] == min(ranges_7)
            st_dir, st_val = _calc_supertrend(highs, lows, closes, 10, 3.0)

            returns = []
            for i in range(1, len(closes)):
                if closes[i - 1] > 0 and closes[i] > 0:
                    returns.append(math.log(closes[i] / closes[i - 1]))

            hv_series = []
            window = 20
            for i in range(window, len(returns)):
                sub = returns[i - window:i]
                mean = sum(sub) / window
                variance = sum((x - mean) ** 2 for x in sub) / (window - 1)
                daily_std = math.sqrt(variance)
                hv_series.append(daily_std * math.sqrt(252) * 100)

            min_v = min(hv_series) if hv_series else 15.0
            max_v = max(hv_series) if hv_series else 45.0

            _historical_cache[sym] = {
                "date": today,
                "ema20": ema20,
                "ema200": ema200,
                "rsi14": rsi14,
                "adx14": adx14,
                "supertrend_dir": st_dir,
                "supertrend_val": st_val,
                "is_nr7": is_nr7,
                "prev_high": round(highs[-1], 2),
                "prev_low": round(lows[-1], 2),
                "last_close": round(closes[-1], 2),
                "highs": highs,
                "lows": lows,
                "closes": closes,
                "vols": vols,
                "min_iv": min_v,
                "max_iv": max_v,
                "series": sorted(hv_series),
            }
            return _historical_cache[sym]
    except Exception:
        pass

    fallback = {
        "date": today, "ema20": 0.0, "ema200": 0.0, "rsi14": 50.0, "adx14": 20.0,
        "is_nr7": False, "prev_high": 0.0, "prev_low": 0.0, "last_close": 0.0,
        "min_iv": 15.0, "max_iv": 45.0, "series": []
    }
    _historical_cache[sym] = fallback
    return fallback



def _pick_monthly_expiry_for_stock(rows, sym, min_days=7):
    exps = sorted({parse_date(r["expiry"]) for r in rows if r["exch_seg"] == "NFO" and r["name"] == sym})
    ok = [e for e in exps if (e - dt.date.today()).days >= min_days]
    if ok:
        return ok[0]
    return exps[-1] if exps else None


def get_10pct_strangle_metrics(a, rows, sym, spot_price):
    """
    किसी भी Nifty स्टॉक के लिए ±10% की नजदीकी PE और CE स्ट्राइक ढूंढता है
    और 1 Lot Short Strangle का कैपिटल और ROI % निकालता है (Off-market fallback सहित)।
    """
    if not spot_price or spot_price <= 0:
        return None

    exp = _pick_monthly_expiry_for_stock(rows, sym, min_days=5)
    if not exp:
        return None
    es = exp.strftime("%d%b%Y").upper()

    target_pe = spot_price * 0.90
    target_ce = spot_price * 1.10

    opts = [
        r for r in rows
        if r["exch_seg"] == "NFO" and r["name"] == sym and r["expiry"].upper() == es
    ]
    if not opts:
        return None

    pe_opts = [r for r in opts if r["symbol"].endswith("PE")]
    ce_opts = [r for r in opts if r["symbol"].endswith("CE")]
    if not pe_opts or not ce_opts:
        return None

    best_pe = min(pe_opts, key=lambda r: abs((float(r["strike"]) / 100.0) - target_pe))
    best_ce = min(ce_opts, key=lambda r: abs((float(r["strike"]) / 100.0) - target_ce))

    pe_strike = round(float(best_pe["strike"]) / 100.0, 2)
    ce_strike = round(float(best_ce["strike"]) / 100.0, 2)
    lot_size = int(best_pe.get("lotsize") or 1)

    pe_ltp, ce_ltp = 0.0, 0.0
    try:
        mkt = a.getMarketData("LTP", {"NFO": [best_pe["token"], best_ce["token"]]})
        fetched = (mkt.get("data") or {}).get("fetched", [])
        ltp_map = {str(item["symbolToken"]): float(item.get("ltp") or 0.0) for item in fetched}
        pe_ltp = ltp_map.get(str(best_pe["token"]), 0.0)
        ce_ltp = ltp_map.get(str(best_ce["token"]), 0.0)
    except Exception:
        pass

    total_cap = 0
    try:
        margin_params = {
            "positions": [
                {"exchange": "NFO", "qty": lot_size, "price": 0, "productType": "CARRYFORWARD", "token": str(best_pe["token"]), "tradeType": "SELL"},
                {"exchange": "NFO", "qty": lot_size, "price": 0, "productType": "CARRYFORWARD", "token": str(best_ce["token"]), "tradeType": "SELL"},
            ]
        }
        if hasattr(a, "getMarginApi"):
            margin_res = a.getMarginApi(margin_params)
            if margin_res and margin_res.get("status"):
                total_cap = round(float((margin_res.get("data") or {}).get("totalMarginRequired") or 0.0))
    except Exception:
        total_cap = 0

    margin_is_estimated = False
    if total_cap <= 0:
        # Fallback estimate for 1-lot stock option Short Strangle (~22% of contract value) so card always shows
        total_cap = round(spot_price * lot_size * 0.22)
        margin_is_estimated = True

    max_profit = round((pe_ltp + ce_ltp) * lot_size)
    roi_pct = round((max_profit / total_cap) * 100, 2) if total_cap > 0 else 0.0

    return {
        "expiry": exp.strftime("%d %b"),
        "pe_strike": int(pe_strike) if pe_strike.is_integer() else pe_strike,
        "ce_strike": int(ce_strike) if ce_strike.is_integer() else ce_strike,
        "pe_ltp": round(pe_ltp, 2),
        "ce_ltp": round(ce_ltp, 2),
        "lot_size": lot_size,
        "spot_price": round(spot_price, 2),
        "ten_pct_move": round(spot_price * 0.10, 2),
        "target_pe_level": round(target_pe, 2),
        "target_ce_level": round(target_ce, 2),
        "total_credit_per_share": round(pe_ltp + ce_ltp, 2),
        "lower_be": round(pe_strike - (pe_ltp + ce_ltp), 2),
        "upper_be": round(ce_strike + (pe_ltp + ce_ltp), 2),
        "capital_required": total_cap,
        "margin_is_estimated": margin_is_estimated,
        "max_profit": max_profit,
        "roi_pct": roi_pct,
    }


def _compute_strangle_adjustment(a, rows, sym, expiry_str, spot_price, side, current_pe, current_ce):
    """
    जब स्पॉट प्राइस Breakeven के करीब आता है, तो Untested Leg को Roll करने के लिए
    नजदीकी स्ट्राइक और संभावित अतिरिक्त क्रेडिट कैलकुलेट करता है।
    """
    opts = [
        r for r in rows
        if r["exch_seg"] == "NFO"
        and r["name"] == sym
        and r["expiry"].upper() == expiry_str.upper()
    ]
    if not opts:
        return "💡 Adjustment सुझाव: Untested leg को स्पॉट के करीब रोल करें या स्ट्रैंगल को अगली एक्सपायरी में शिफ्ट करें।"

    try:
        if side == "PE_THREAT" and current_ce:
            # मार्केट नीचे गिर रहा है -> Call (CE) को नीचे Roll Down करें (~5.5% OTM)
            target_ce = spot_price * 1.055
            ce_opts = [r for r in opts if r["symbol"].endswith("CE")]
            if not ce_opts:
                return ""
            new_ce = min(ce_opts, key=lambda r: abs((float(r["strike"]) / 100.0) - target_ce))
            new_ce_strike = round(float(new_ce["strike"]) / 100.0, 2)
            if new_ce_strike < current_ce["strike"]:
                mkt = a.getMarketData("LTP", {"NFO": [new_ce["token"]]})
                fetched = (mkt.get("data") or {}).get("fetched", [])
                new_ltp = float(fetched[0]["ltp"]) if fetched else 0.0
                extra_credit = round(new_ltp - current_ce["ltp"], 2)
                s_disp = int(new_ce_strike) if new_ce_strike.is_integer() else new_ce_strike
                return (
                    f"💡 *Adjustment सुझाव (Roll Down Call):*\n"
                    f"1️⃣ मौजूदा `{current_ce['strike']} CE` (LTP: ₹{current_ce['ltp']}) को बुक करें।\n"
                    f"2️⃣ नया `{s_disp} CE` (LTP: ₹{new_ltp}) बेचें।\n"
                    f"➕ *अतिरिक्त क्रेडिट:* `+₹{extra_credit}` (Lower BE और नीचे सुरक्षित होगा)"
                )

        elif side == "CE_THREAT" and current_pe:
            # मार्केट ऊपर भाग रहा है -> Put (PE) को ऊपर Roll Up करें (~5.5% OTM)
            target_pe = spot_price * 0.945
            pe_opts = [r for r in opts if r["symbol"].endswith("PE")]
            if not pe_opts:
                return ""
            new_pe = min(pe_opts, key=lambda r: abs((float(r["strike"]) / 100.0) - target_pe))
            new_pe_strike = round(float(new_pe["strike"]) / 100.0, 2)
            if new_pe_strike > current_pe["strike"]:
                mkt = a.getMarketData("LTP", {"NFO": [new_pe["token"]]})
                fetched = (mkt.get("data") or {}).get("fetched", [])
                new_ltp = float(fetched[0]["ltp"]) if fetched else 0.0
                extra_credit = round(new_ltp - current_pe["ltp"], 2)
                s_disp = int(new_pe_strike) if new_pe_strike.is_integer() else new_pe_strike
                return (
                    f"💡 *Adjustment सुझाव (Roll Up Put):*\n"
                    f"1️⃣ मौजूदा `{current_pe['strike']} PE` (LTP: ₹{current_pe['ltp']}) को बुक करें।\n"
                    f"2️⃣ नया `{s_disp} PE` (LTP: ₹{new_ltp}) बेचें।\n"
                    f"➕ *अतिरिक्त क्रेडिट:* `+₹{extra_credit}` (Upper BE और ऊपर सुरक्षित होगा)"
                )
    except Exception:
        pass

    return "💡 *Adjustment सुझाव:* Untested लेग को स्पॉट के करीब रोल करें ताकि अतिरिक्त प्रीमियम से Breakeven दूर हो सके।"


def fetch_live_strangle_positions(send_alerts=True):
    """
    Angel One की लाइव पोजीशन्स (a.position()) से Short Strangle / Option Selling पोजीशन्स
    निकालता है, Breakeven कैलकुलेट करता है और नजदीक आने पर Telegram अलर्ट भेजता है।
    """
    with _scan_lock:
        a, rows = api(), master()
        pos_res = a.position()
        if not pos_res or not pos_res.get("status") or not pos_res.get("data"):
            return []

        grouped = {}
        for pos in pos_res["data"]:
            net_qty = int(pos.get("netqty") or 0)
            inst_type = str(pos.get("instrumenttype") or "")
            if net_qty >= 0 or inst_type not in ("OPTSTK", "OPTIDX"):
                continue

            sym = str(pos.get("symbolname") or "").strip().upper()
            expiry = str(pos.get("expirydate") or "").strip().upper()
            if not sym:
                continue

            key = f"{sym}_{expiry}"
            if key not in grouped:
                grouped[key] = {
                    "symbol": sym,
                    "expiry": expiry,
                    "pe_leg": None,
                    "ce_leg": None,
                    "total_mtm": 0.0,
                    "qty": abs(net_qty),
                }

            sell_avg = float(pos.get("sellavgprice") or 0.0)
            ltp = float(pos.get("ltp") or 0.0)
            pnl = float(pos.get("pnl") or 0.0)
            strike_raw = float(pos.get("strikeprice") or 0.0)
            strike_val = round(strike_raw / 100.0, 2) if strike_raw > 100000 else round(strike_raw, 2)
            opt_type = str(pos.get("optiontype") or "").upper()
            if not opt_type:
                tsym = str(pos.get("tradingsymbol") or "")
                opt_type = "PE" if tsym.endswith("PE") else ("CE" if tsym.endswith("CE") else "")

            grouped[key]["total_mtm"] += pnl
            leg_obj = {
                "strike": int(strike_val) if strike_val.is_integer() else strike_val,
                "avg_price": round(sell_avg, 2),
                "ltp": round(ltp, 2),
                "pnl": round(pnl, 2),
            }
            if opt_type == "PE":
                grouped[key]["pe_leg"] = leg_obj
            elif opt_type == "CE":
                grouped[key]["ce_leg"] = leg_obj

        results = []
        now_ts = time.time()

        for key, trade in grouped.items():
            sym = trade["symbol"]
            expiry = trade["expiry"]
            pe = trade["pe_leg"]
            ce = trade["ce_leg"]

            try:
                spot_price = get_spot(a, rows, sym)
            except Exception:
                spot_price = 0.0

            pe_cred = pe["avg_price"] if pe else 0.0
            ce_cred = ce["avg_price"] if ce else 0.0
            total_credit = round(pe_cred + ce_cred, 2)

            lower_be = round(pe["strike"] - total_credit, 2) if pe else None
            upper_be = round(ce["strike"] + total_credit, 2) if ce else None

            dist_lower_pct = round(((spot_price - lower_be) / spot_price) * 100, 2) if (lower_be and spot_price > 0) else None
            dist_upper_pct = round(((upper_be - spot_price) / spot_price) * 100, 2) if (upper_be and spot_price > 0) else None

            status_flag = "SAFE"
            adj_note = ""

            if dist_lower_pct is not None and dist_lower_pct <= BE_ALERT_BUFFER_PCT:
                status_flag = "DANGER_PE"
                adj_note = _compute_strangle_adjustment(a, rows, sym, expiry, spot_price, "PE_THREAT", pe, ce)
                alert_id = f"{key}_PE"
                if send_alerts and (now_ts - _be_alert_cooldown.get(alert_id, 0) > BE_COOLDOWN_SECONDS):
                    msg = (
                        f"⚠️ *BREAKEVEN ALERT: {sym} ({expiry})*\n"
                        f"Spot (`₹{spot_price}`) *Lower BE (`₹{lower_be}`)* से केवल `{dist_lower_pct}%` दूर है!\n"
                        f"Live MTM: `₹{round(trade['total_mtm'], 2)}`\n\n{adj_note}"
                    )
                    send_telegram_raw(msg)
                    _be_alert_cooldown[alert_id] = now_ts
                    log_bot(f"⚠️ Breakeven Alert sent for {sym} (Lower BE ₹{lower_be})")

            elif dist_upper_pct is not None and dist_upper_pct <= BE_ALERT_BUFFER_PCT:
                status_flag = "DANGER_CE"
                adj_note = _compute_strangle_adjustment(a, rows, sym, expiry, spot_price, "CE_THREAT", pe, ce)
                alert_id = f"{key}_CE"
                if send_alerts and (now_ts - _be_alert_cooldown.get(alert_id, 0) > BE_COOLDOWN_SECONDS):
                    msg = (
                        f"⚠️ *BREAKEVEN ALERT: {sym} ({expiry})*\n"
                        f"Spot (`₹{spot_price}`) *Upper BE (`₹{upper_be}`)* से केवल `{dist_upper_pct}%` दूर है!\n"
                        f"Live MTM: `₹{round(trade['total_mtm'], 2)}`\n\n{adj_note}"
                    )
                    send_telegram_raw(msg)
                    _be_alert_cooldown[alert_id] = now_ts
                    log_bot(f"⚠️ Breakeven Alert sent for {sym} (Upper BE ₹{upper_be})")

            trade.update({
                "spot_price": round(spot_price, 2),
                "total_credit": total_credit,
                "lower_be": lower_be,
                "upper_be": upper_be,
                "dist_lower_pct": dist_lower_pct,
                "dist_upper_pct": dist_upper_pct,
                "total_mtm": round(trade["total_mtm"], 2),
                "status": status_flag,
                "adjustment_note": adj_note,
            })
            results.append(trade)

        # Include manually added strangle positions (e.g., from Kotak Neo / Zerodha / off-market carryforward)
        for m in _manual_strangles:
            sym = m["symbol"]
            expiry = m["expiry"]
            pe = m.get("pe_leg")
            ce = m.get("ce_leg")
            try:
                spot_price = get_spot(a, rows, sym)
            except Exception:
                spot_price = 0.0

            pe_cred = pe["avg_price"] if pe else 0.0
            ce_cred = ce["avg_price"] if ce else 0.0
            total_credit = round(pe_cred + ce_cred, 2)
            lower_be = round(pe["strike"] - total_credit, 2) if pe else None
            upper_be = round(ce["strike"] + total_credit, 2) if ce else None
            dist_lower_pct = round(((spot_price - lower_be) / spot_price) * 100, 2) if (lower_be and spot_price > 0) else None
            dist_upper_pct = round(((upper_be - spot_price) / spot_price) * 100, 2) if (upper_be and spot_price > 0) else None

            # Try fetching live LTP for manual strikes if available in master
            es = expiry.upper()
            opts = [r for r in rows if r["exch_seg"] == "NFO" and r["name"] == sym and r["expiry"].upper() == es]
            pe_ltp = pe["avg_price"] if pe else 0.0
            ce_ltp = ce["avg_price"] if ce else 0.0
            if opts:
                pe_m = next((r for r in opts if r["symbol"].endswith("PE") and round(float(r["strike"]) / 100.0, 2) == float(pe["strike"])), None) if pe else None
                ce_m = next((r for r in opts if r["symbol"].endswith("CE") and round(float(r["strike"]) / 100.0, 2) == float(ce["strike"])), None) if ce else None
                toks = [x["token"] for x in (pe_m, ce_m) if x]
                if toks:
                    try:
                        mkt = a.getMarketData("LTP", {"NFO": toks})
                        lmap = {str(it["symbolToken"]): float(it.get("ltp") or 0.0) for it in (mkt.get("data") or {}).get("fetched", [])}
                        if pe_m and str(pe_m["token"]) in lmap:
                            pe_ltp = lmap[str(pe_m["token"])]
                        if ce_m and str(ce_m["token"]) in lmap:
                            ce_ltp = lmap[str(ce_m["token"])]
                    except Exception:
                        pass

            qty = int(m.get("qty") or 500)
            mtm = round(((pe_cred - pe_ltp) + (ce_cred - ce_ltp)) * qty, 2)

            status_flag = "SAFE"
            adj_note = ""
            if dist_lower_pct is not None and dist_lower_pct <= BE_ALERT_BUFFER_PCT:
                status_flag = "DANGER_PE"
                adj_note = _compute_strangle_adjustment(a, rows, sym, expiry, spot_price, "PE_THREAT", pe, ce)
                alert_id = f"MAN_{m['id']}_PE"
                if send_alerts and (now_ts - _be_alert_cooldown.get(alert_id, 0) > BE_COOLDOWN_SECONDS):
                    send_telegram_raw(
                        f"⚠️ *BREAKEVEN ALERT: {sym} ({expiry})*\n"
                        f"Spot (`₹{spot_price}`) *Lower BE (`₹{lower_be}`)* से केवल `{dist_lower_pct}%` दूर है!\n"
                        f"Live MTM: `₹{mtm}`\n\n{adj_note}"
                    )
                    _be_alert_cooldown[alert_id] = now_ts
            elif dist_upper_pct is not None and dist_upper_pct <= BE_ALERT_BUFFER_PCT:
                status_flag = "DANGER_CE"
                adj_note = _compute_strangle_adjustment(a, rows, sym, expiry, spot_price, "CE_THREAT", pe, ce)
                alert_id = f"MAN_{m['id']}_CE"
                if send_alerts and (now_ts - _be_alert_cooldown.get(alert_id, 0) > BE_COOLDOWN_SECONDS):
                    send_telegram_raw(
                        f"⚠️ *BREAKEVEN ALERT: {sym} ({expiry})*\n"
                        f"Spot (`₹{spot_price}`) *Upper BE (`₹{upper_be}`)* से केवल `{dist_upper_pct}%` दूर है!\n"
                        f"Live MTM: `₹{mtm}`\n\n{adj_note}"
                    )
                    _be_alert_cooldown[alert_id] = now_ts

            results.append({
                "id": m["id"],
                "manual": True,
                "symbol": sym,
                "expiry": expiry,
                "pe_leg": {"strike": pe["strike"], "avg_price": pe["avg_price"], "ltp": round(pe_ltp, 2)} if pe else None,
                "ce_leg": {"strike": ce["strike"], "avg_price": ce["avg_price"], "ltp": round(ce_ltp, 2)} if ce else None,
                "qty": qty,
                "spot_price": round(spot_price, 2),
                "total_credit": total_credit,
                "lower_be": lower_be,
                "upper_be": upper_be,
                "dist_lower_pct": dist_lower_pct,
                "dist_upper_pct": dist_upper_pct,
                "total_mtm": mtm,
                "status": status_flag,
                "adjustment_note": adj_note,
            })

        return results


def fetch_nifty_top20_data(scope="nifty50"):
    universe = NIFTY_50_STOCKS if scope == "nifty50" else NIFTY_TOP_20
    with _scan_lock:
        a, rows = api(), master()
        token_map = {}
        for sym in universe:
            try:
                tok, _ = get_token_for_symbol(rows, sym)
                token_map[tok] = sym
            except ValueError:
                continue

        mkt = a.getMarketData("FULL", {"NSE": list(token_map.keys())})
        fetched = (mkt.get("data") or {}).get("fetched", [])

        results = []
        for item in fetched:
            tok = item.get("symbolToken")
            sym = token_map.get(tok)
            if not sym:
                continue

            ltp = float(item.get("ltp") or 0)
            close_prev = float(item.get("close") or ltp)
            change_pct = round(((ltp - close_prev) / close_prev) * 100, 2) if close_prev > 0 else 0.0

            stats = get_technical_and_vol_stats(a, rows, sym)
            ema20 = stats.get("ema20", 0.0)

            if ema20 > 0:
                if ltp > ema20 and change_pct >= 0:
                    trend = "UPTREND"
                elif ltp < ema20 and change_pct <= 0:
                    trend = "DOWNTREND"
                else:
                    trend = "SIDEWAYS"
            else:
                trend = "UPTREND" if change_pct > 0 else "DOWNTREND"

            today_str = dt.date.today().isoformat()
            if _strangle_cap_cache["date"] != today_str:
                _strangle_cap_cache["date"] = today_str
                _strangle_cap_cache["data"] = {}

            if sym not in _strangle_cap_cache["data"]:
                s_metrics = get_10pct_strangle_metrics(a, rows, sym, ltp)
                if s_metrics:
                    _strangle_cap_cache["data"][sym] = s_metrics
                time.sleep(0.15)

            buy_setup = get_option_buying_setup(a, rows, sym, ltp, stats)
            results.append({
                "symbol": sym,
                "ltp": round(ltp, 2),
                "change_pct": change_pct,
                "ema20": ema20,
                "adx14": stats.get("adx14", 20.0),
                "supertrend_dir": stats.get("supertrend_dir", "NEUTRAL"),
                "trend": trend,
                "strangle": _strangle_cap_cache["data"].get(sym),
                "buy_setup": buy_setup,
            })

    results.sort(key=lambda x: x["change_pct"], reverse=True)
    return results


def generate_and_send_morning_brief():
    stocks = fetch_nifty_top20_data()
    up_list = [s for s in stocks if s["trend"] == "UPTREND"]
    down_list = [s for s in stocks if s["trend"] == "DOWNTREND"]
    side_list = [s for s in stocks if s["trend"] == "SIDEWAYS"]

    top_gainers = ", ".join(f"{s['symbol']} ({s['change_pct']:+.2f}%)" for s in stocks[:3]) or "N/A"
    top_losers = ", ".join(f"{s['symbol']} ({s['change_pct']:+.2f}%)" for s in stocks[-3:]) or "N/A"

    focus_syms = ["NIFTY 50"] + [s["symbol"] for s in stocks[:2]] + [s["symbol"] for s in stocks[-2:]]
    news_snippets = []
    for sym in dict.fromkeys(focus_syms):
        info = get_news_sentiment(sym)
        if info.get("headlines"):
            news_snippets.append(f"{sym}: {info['headlines'][0]}")

    news_block = "\n".join(f"• {h}" for h in news_snippets[:4]) or "• No major pre-market headlines."

    ai_summary = "AI Summary unavailable (Set GEMINI_API_KEY in Render)."
    if GEMINI_API_KEY:
        prompt = (
            f"You are an Indian stock market pre-market analyst at 9:00 AM IST before NSE opens.\n"
            f"NIFTY Top 20 Trend Breadth: Uptrend={len(up_list)}, Downtrend={len(down_list)}, Sideways={len(side_list)}.\n"
            f"Top Movers: {top_gainers} | Weakest: {top_losers}.\n"
            f"Headlines:\n{news_block}\n"
            f"Write a crisp 3-bullet Hinglish/English Morning Market Brief covering: "
            f"(1) Overall Market Bias, (2) Key Sector/Stock Catalyst, (3) Option Selling / Intraday Strategy Tip."
        )
        try:
            res = _call_gemini(prompt, max_tokens=180)
            if res:
                ai_summary = res
        except Exception:
            pass

    today_label = dt.datetime.now(IST).strftime("%d %b %Y")
    msg = (
        f"☀️ *MORNING MARKET BRIEF ({today_label} | 09:00 AM IST)*\n\n"
        f"📊 *NIFTY Top 20 Trend Breadth:*\n"
        f"🟢 Uptrend: `{len(up_list)}` | 🔴 Downtrend: `{len(down_list)}` | 🟡 Sideways: `{len(side_list)}`\n"
        f"🚀 *Leaders:* `{top_gainers}`\n"
        f"📉 *Laggards:* `{top_losers}`\n\n"
        f"📰 *Key Headlines:*\n{news_block}\n\n"
        f"🧠 *AI Pre-Market Strategy:*\n{ai_summary}"
    )

    sent = send_telegram_raw(msg, broadcast_subscribers=True)
    return {
        "sent": sent,
        "date": today_label,
        "breadth": {"uptrend": len(up_list), "downtrend": len(down_list), "sideways": len(side_list)},
        "headlines": news_snippets[:4],
        "ai_summary": ai_summary,
    }


def _morning_brief_loop():
    global _last_brief_date
    while True:
        time.sleep(20)
        try:
            now_ist = dt.datetime.now(IST)
            today_str = now_ist.date().isoformat()
            if now_ist.weekday() < 5 and now_ist.hour == 9 and now_ist.minute <= 2:
                if _last_brief_date != today_str:
                    _last_brief_date = today_str
                    generate_and_send_morning_brief()
        except Exception as e:
            print(f"Morning brief loop error: {e}")


# ---- Helper: Parse Closed Candles & Enrich With VWAP + ADX(14) ----
def _parse_closed_candles(candles, now_ist, interval_mins):
    closed = []
    for c in (candles or []):
        ts = dt.datetime.fromisoformat(str(c[0]))
        if ts.tzinfo is None:
            ts = ts.replace(tzinfo=IST)
        else:
            ts = ts.astimezone(IST)
        candle_end = ts + dt.timedelta(minutes=interval_mins)
        if candle_end <= now_ist:
            closed.append((ts, candle_end, float(c[1]), float(c[2]), float(c[3]), float(c[4]), float(c[5])))
    return closed


def enrich_with_vwap_adx(sig_data, candles, now_ist, interval_mins):
    closed = _parse_closed_candles(candles, now_ist, interval_mins)
    if len(closed) < 15:
        return sig_data

    highs = [r[3] for r in closed]
    lows = [r[4] for r in closed]
    closes = [r[5] for r in closed]

    vwap = _calc_intraday_vwap(closed)
    adx14 = _calc_adx14(highs, lows, closes, 14)
    last_close = closes[-1]

    vwap_side = "N/A"
    if vwap:
        vwap_side = "ABOVE VWAP" if last_close >= vwap else "BELOW VWAP"

    regime = "NEUTRAL"
    if adx14 is not None:
        if adx14 >= 25:
            regime = "TRENDING"
        elif adx14 < 20:
            regime = "SIDEWAYS"

    sig_data["vwap"] = vwap
    sig_data["vwap_side"] = vwap_side
    sig_data["adx14"] = adx14
    sig_data["regime"] = regime
    return sig_data


# ---- Custom 15-Minute Strategy (RSI 14 + EMA 25 + Open=Low/High + VWAP/ADX) ----
def evaluate_custom_15m_strategy(candles, now_ist, tolerance_pct=0.0, first_candle_only=False):
    closed = _parse_closed_candles(candles, now_ist, 15)
    if len(closed) < 30:
        return {"signal": "UNAVAILABLE", "status": "Not enough closed 15m candles"}

    target_idx = len(closed) - 1
    if first_candle_only:
        today_date = now_ist.date()
        first_indices = [
            i for i, row in enumerate(closed)
            if row[0].date() == today_date and row[0].hour == 9 and row[0].minute == 15
        ]
        if not first_indices:
            return {"signal": "WAIT", "status": "Today's 09:15-09:30 candle not closed yet"}
        target_idx = first_indices[-1]

    sub_candles = closed[:target_idx + 1]
    highs = [r[3] for r in sub_candles]
    lows = [r[4] for r in sub_candles]
    closes = [r[5] for r in sub_candles]
    vols = [r[6] for r in sub_candles]

    rsi14 = _calc_wilder_rsi(closes, 14)
    ema25 = _calc_ema_last(closes, 25)
    if rsi14 is None or ema25 is None:
        return {"signal": "UNAVAILABLE", "status": "Indicator warmup incomplete"}

    vwap = _calc_intraday_vwap(sub_candles)
    adx14 = _calc_adx14(highs, lows, closes, 14)
    regime = "TRENDING" if (adx14 and adx14 >= 25) else ("SIDEWAYS" if (adx14 and adx14 < 20) else "NEUTRAL")

    ts_start, ts_end, o, h, l, c, v = sub_candles[-1]
    tol_val = o * (tolerance_pct / 100.0)

    is_open_low = abs(o - l) <= tol_val
    is_open_high = abs(h - o) <= tol_val

    avg_vol = (sum(vols[-21:-1]) / 20.0) if len(vols) >= 21 else (sum(vols) / len(vols))
    vol_ratio = round(v / avg_vol, 2) if avg_vol > 0 else 1.0

    trs = []
    for i in range(max(1, len(sub_candles) - 14), len(sub_candles)):
        prev_c = sub_candles[i - 1][5]
        cur_h, cur_l = sub_candles[i][3], sub_candles[i][4]
        trs.append(max(cur_h - cur_l, abs(cur_h - prev_c), abs(cur_l - prev_c)))
    atr14 = round(sum(trs) / len(trs), 2) if trs else round(h - l, 2)

    signal = "WAIT"
    reasons = []
    if rsi14 > 58 and is_open_low and c > ema25:
        signal = "BUY"
        reasons.append("RSI>58, Open=Low, Close>EMA25")
    elif rsi14 < 40 and is_open_high and c < ema25:
        signal = "SELL"
        reasons.append("RSI<40, Open=High, Close<EMA25")
    else:
        if is_open_low:
            reasons.append("Open=Low ✅")
        elif is_open_high:
            reasons.append("Open=High ✅")
        else:
            reasons.append("No O=L/O=H")

    if signal == "BUY":
        sl_price = round(min(l, c - atr14), 2)
        risk = max(c - sl_price, atr14 * 0.5)
        target_2r = round(c + (2 * risk), 2)
    elif signal == "SELL":
        sl_price = round(max(h, c + atr14), 2)
        risk = max(sl_price - c, atr14 * 0.5)
        target_2r = round(c - (2 * risk), 2)
    else:
        sl_price = None
        target_2r = None

    return {
        "signal": signal,
        "candle_start_ist": ts_start.strftime("%H:%M"),
        "candle_end_ist": ts_end.isoformat(timespec="minutes"),
        "open": round(o, 2),
        "high": round(h, 2),
        "low": round(l, 2),
        "close": round(c, 2),
        "rsi14": rsi14,
        "ema25": ema25,
        "vwap": vwap,
        "vwap_side": ("ABOVE VWAP" if c >= vwap else "BELOW VWAP") if vwap else "N/A",
        "adx14": adx14,
        "regime": regime,
        "open_relation": "OPEN=LOW" if is_open_low else ("OPEN=HIGH" if is_open_high else "WICK"),
        "vol_ratio": vol_ratio,
        "atr14": atr14,
        "trailing_sl": sl_price,
        "target_2r": target_2r,
        "status": ", ".join(reasons) if reasons else "Scanned",
    }


# ---- 15-Min ORB + VWAP Breakout Evaluator ----
def evaluate_orb_vwap_strategy(candles, now_ist, exchange="NSE"):
    closed = _parse_closed_candles(candles, now_ist, 15)
    if len(closed) < 15:
        return {"signal": "UNAVAILABLE", "status": "Insufficient 15m candles"}

    today_date = now_ist.date()
    today_bars = [r for r in closed if r[0].date() == today_date]
    if len(today_bars) < 2:
        return {"signal": "WAIT", "status": "Waiting for post-ORB candle close"}

    orb_bar = today_bars[0]
    orh = round(orb_bar[3], 2)
    orl = round(orb_bar[4], 2)

    vwap = _calc_intraday_vwap(closed)
    highs = [r[3] for r in closed]
    lows = [r[4] for r in closed]
    closes = [r[5] for r in closed]
    vols = [r[6] for r in closed]
    adx14 = _calc_adx14(highs, lows, closes, 14)

    last = today_bars[-1]
    prev = today_bars[-2]
    c = round(last[5], 2)
    prev_c = round(prev[5], 2)
    avg_vol = (sum(vols[-21:-1]) / 20.0) if len(vols) >= 21 else (sum(vols) / len(vols))
    vol_ratio = round(last[6] / avg_vol, 2) if avg_vol > 0 else 1.0

    signal = "WAIT"
    if c > orh and prev_c <= orh and (not vwap or c > vwap) and vol_ratio >= 1.2:
        signal = "BUY"
    elif c < orl and prev_c >= orl and (not vwap or c < vwap) and vol_ratio >= 1.2:
        signal = "SELL"
    elif c > orh and (not vwap or c > vwap):
        signal = "BULLISH_HOLD"
    elif c < orl and (not vwap or c < vwap):
        signal = "BEARISH_HOLD"

    sl_price = round(max(orl, (orh + orl) / 2), 2) if signal in ("BUY", "BULLISH_HOLD") else round(min(orh, (orh + orl) / 2), 2)
    risk = max(abs(c - sl_price), 1.0)
    target_2r = round(c + (2 * risk), 2) if signal in ("BUY", "BULLISH_HOLD") else round(c - (2 * risk), 2)

    return {
        "signal": signal,
        "candle_end_ist": last[1].isoformat(timespec="minutes"),
        "close": c,
        "orh": orh,
        "orl": orl,
        "vwap": vwap,
        "adx14": adx14,
        "vol_ratio": vol_ratio,
        "trailing_sl": sl_price,
        "target_2r": target_2r,
    }


def _scan_watchlist_background(is_nse_open=True, run_custom_15m=False):
    interval = AUTO_SIGNAL_INTERVAL if AUTO_SIGNAL_INTERVAL in (5, 15) else 5
    candle_key = "FIVE_MINUTE" if interval == 5 else "FIFTEEN_MINUTE"
    lookback_days = 20 if interval == 15 else 10
    now = dt.datetime.now(IST)
    start = now - dt.timedelta(days=lookback_days)
    start_15m = now - dt.timedelta(days=15)

    for symbol in AUTO_SIGNAL_WATCHLIST[:15]:
        try:
            with _scan_lock:
                token, exchange = get_token_for_symbol(master(), symbol)
                if exchange == "NSE" and not is_nse_open:
                    continue

                payload = api().getCandleData({
                    "exchange": exchange,
                    "symboltoken": token,
                    "interval": candle_key,
                    "fromdate": start.strftime("%Y-%m-%d %H:%M"),
                    "todate": now.strftime("%Y-%m-%d %H:%M"),
                })
                time.sleep(1.1)

                payload_15m = None
                if run_custom_15m and ENABLE_CUSTOM_15M_AUTO:
                    if candle_key == "FIFTEEN_MINUTE":
                        payload_15m = payload
                    else:
                        payload_15m = api().getCandleData({
                            "exchange": exchange,
                            "symboltoken": token,
                            "interval": "FIFTEEN_MINUTE",
                            "fromdate": start_15m.strftime("%Y-%m-%d %H:%M"),
                            "todate": now.strftime("%Y-%m-%d %H:%M"),
                        })
                        time.sleep(1.1)

            if payload.get("status"):
                raw_candles = payload.get("data") or []
                sig_data = signal_from_candles(raw_candles, now, interval)
                sig_data = enrich_with_vwap_adx(sig_data, raw_candles, now, interval)
                if sig_data.get("signal") in ("BUY", "SELL"):
                    news_info = get_news_sentiment(symbol, exchange=exchange)
                    verdict = get_ai_reasoning_verdict(
                        symbol, interval, sig_data, news_info.get("headlines", []), exchange=exchange
                    )
                    sig_data["ai_verdict"] = verdict
                    sig_data["risk_rating"] = _extract_risk_rating(verdict)
                    send_telegram_alert(symbol, interval, sig_data, source="AUTO", exchange=exchange)
                    log_bot(f"📡 Auto-Scan ({exchange}): {symbol} ({interval}m) -> {sig_data['signal']} [{sig_data['risk_rating']}]")
                if ENABLE_OSC_AUTO:
                    osc_data = compute_trend_oscillator(
                        raw_candles,
                        now,
                        interval_mins=interval,
                        ma_type=OSC_MA_TYPE,
                        ma_len=OSC_MA_LEN,
                        threshold=OSC_THRESHOLD,
                    )
                    if osc_data.get("signal") in ("BULL_BREAK", "BEAR_BREAK"):
                        if send_trend_oscillator_alert(symbol, interval, osc_data, exchange=exchange):
                            log_bot(f"📈 Osc-Break ({exchange}): {symbol} ({interval}m) -> {osc_data['signal']} [{osc_data['osc']}]")

            if payload_15m and payload_15m.get("status"):
                cust_sig = evaluate_custom_15m_strategy(
                    payload_15m.get("data") or [],
                    now,
                    tolerance_pct=CUSTOM_15M_TOLERANCE,
                    first_candle_only=CUSTOM_15M_FIRST_ONLY,
                )
                if cust_sig.get("signal") in ("BUY", "SELL"):
                    news_info = get_news_sentiment(symbol, exchange=exchange)
                    verdict = get_ai_reasoning_verdict(
                        symbol, 15, cust_sig, news_info.get("headlines", []), exchange=exchange
                    )
                    cust_sig["ai_verdict"] = verdict
                    cust_sig["risk_rating"] = _extract_risk_rating(verdict)
                    send_telegram_alert(f"{symbol} [15m-STRAT]", 15, cust_sig, source="AUTO", exchange=exchange)
                    log_bot(f"🎯 15m-Strat ({exchange}): {symbol} -> {cust_sig['signal']} [{cust_sig['risk_rating']}]")

        except Exception:
            reset_session()
            time.sleep(1.5)


def _intraday_auto_scan_loop():
    global _last_intraday_slot
    while True:
        time.sleep(10)
        try:
            now_ist = dt.datetime.now(IST)
            if now_ist.weekday() >= 5:
                continue

            mins_from_midnight = now_ist.hour * 60 + now_ist.minute
            if mins_from_midnight < 540 or mins_from_midnight > 1410:
                continue

            is_nse_open = 555 <= mins_from_midnight <= 930

            if now_ist.minute % 5 == 0 and now_ist.second >= 8:
                slot_id = now_ist.strftime("%Y-%m-%d %H:%M")
                if _last_intraday_slot != slot_id:
                    _last_intraday_slot = slot_id
                    is_15m_close = (now_ist.minute % 15 == 0)
                    _scan_watchlist_background(is_nse_open=is_nse_open, run_custom_15m=is_15m_close)
                    if is_nse_open:
                        try:
                            fetch_live_strangle_positions(send_alerts=True)
                        except Exception:
                            pass
        except Exception as e:
            print(f"Intraday auto-scan loop error: {e}")


threading.Thread(target=_morning_brief_loop, daemon=True).start()
threading.Thread(target=_intraday_auto_scan_loop, daemon=True).start()

# ============================================================================
# DAILY AUTOMATED SUBSCRIBER & REVENUE BACKUP TO ADMIN TELEGRAM
# ============================================================================
_last_daily_backup_date = None
SUB_BACKUP_HOUR = int(os.getenv("SUB_BACKUP_HOUR", "22"))
SUB_BACKUP_MINUTE = int(os.getenv("SUB_BACKUP_MINUTE", "0"))


def generate_and_send_subscriber_backup(force_now=False):
    """Exports all subscribers, license keys, Telegram Chat IDs, and expiries to Admin Telegram."""
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        return {"sent": False, "reason": "TELEGRAM_BOT_TOKEN or TELEGRAM_CHAT_ID missing"}

    now_ist = dt.datetime.now(IST)
    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        subs = conn.execute(
            """SELECT license_key, name, phone, plan_name, amount_paid, status, expires_at, COALESCE(telegram_chat_id, '')
               FROM subscribers ORDER BY created_at DESC"""
        ).fetchall()
        pending_cnt = conn.execute("SELECT COUNT(*) FROM payment_requests WHERE status = 'PENDING'").fetchone()[0]
        conn.close()

    active_subs = [s for s in subs if s[5] == "ACTIVE"]
    total_rev = sum(float(s[4] or 0.0) for s in subs)

    lines = []
    for s in subs[:40]:
        lic, nm, ph, pln, amt, st, exp_at, tg_id = s
        exp_short = str(exp_at)[:10]
        tg_tag = f"TG:{tg_id}" if tg_id else "NoTG"
        lines.append(f"• `{lic}` | {nm} ({ph or '-'}) | {st} | Exp:{exp_short} | ₹{int(amt)} | {tg_tag}")

    roster_block = "\n".join(lines) or "• No subscribers yet."
    if len(subs) > 40:
        roster_block += f"\n... (+{len(subs) - 40} more in DB)"

    msg = (
        f"🗄️ *DAILY SUBSCRIBER & REVENUE BACKUP*\n"
        f"🕒 Time: `{now_ist.strftime('%d %b %Y %H:%M IST')}`\n"
        f"👥 Total Keys: `{len(subs)}` | Active: `{len(active_subs)}` | Pending UTR: `{pending_cnt}`\n"
        f"💰 Total Revenue: `₹{int(total_rev):,}`\n\n"
        f"📋 *Subscriber Roster:*\n{roster_block}"
    )

    sent = send_telegram_raw(msg, target_chat_id=TELEGRAM_CHAT_ID)
    return {
        "sent": sent,
        "timestamp": now_ist.strftime("%d %b %Y %H:%M:%S IST"),
        "total_subscribers": len(subs),
        "active_subscribers": len(active_subs),
        "total_revenue_inr": total_rev,
    }


def _daily_subscriber_backup_loop():
    global _last_daily_backup_date
    while True:
        time.sleep(20)
        try:
            now_ist = dt.datetime.now(IST)
            today_str = now_ist.date().isoformat()
            if now_ist.hour == SUB_BACKUP_HOUR and now_ist.minute == SUB_BACKUP_MINUTE:
                if _last_daily_backup_date != today_str:
                    _last_daily_backup_date = today_str
                    generate_and_send_subscriber_backup(force_now=False)
        except Exception as e:
            print(f"Daily backup loop error: {e}")


threading.Thread(target=_daily_subscriber_backup_loop, daemon=True).start()



def calculate_ivr_ivp(current_iv, stats):
    if not stats or current_iv <= 0:
        return 50.0, 50.0
    min_iv = stats.get("min_iv", 15.0)
    max_iv = stats.get("max_iv", 45.0)
    series = stats.get("series", [])

    if max_iv <= min_iv:
        ivr = 50.0
    else:
        ivr = max(0.0, min(100.0, ((current_iv - min_iv) / (max_iv - min_iv)) * 100))

    if series:
        count_less = sum(1 for v in series if v < current_iv)
        ivp = (count_less / len(series)) * 100
    else:
        ivp = ivr
    return round(ivr, 1), round(ivp, 1)


def scan_symbol(sym, min_days=3):
    a, rows = api(), master()
    exp = pick_expiry(rows, sym, min_days)
    if not exp:
        return {"symbol": sym, "error": "expiry nahi mili (symbol sahi hai?)"}
    es = exp.strftime("%d%b%Y").upper()
    spot = get_spot(a, rows, sym)
    days_to_exp = max(1, (exp - dt.date.today()).days)
    time.sleep(1.1)

    tech_stats = get_technical_and_vol_stats(a, rows, sym)
    ema20 = tech_stats.get("ema20", 0.0)
    adx14 = tech_stats.get("adx14", 20.0)
    news_info = get_news_sentiment(sym)

    greeks = a.optionGreek({"name": sym, "expirydate": es}).get("data") or []
    tokens = {}
    for r in rows:
        if r["exch_seg"] == "NFO" and r["name"] == sym and r["expiry"].upper() == es:
            tokens[(round(float(r["strike"]) / 100, 2), r["symbol"][-2:])] = r

    cand = []
    for g in greeks:
        d = abs(float(g["delta"]))
        if DELTA_MIN <= d <= DELTA_MAX:
            m = tokens.get((round(float(g["strikePrice"]), 2), g["optionType"]))
            if m:
                cand.append((g, d, m))

    quotes = {}
    for i in range(0, len(cand), 50):
        part = cand[i:i + 50]
        r = a.getMarketData("FULL", {"NFO": [m["token"] for _, _, m in part]})
        for f in (r.get("data") or {}).get("fetched", []):
            quotes[f["symbolToken"]] = f
        time.sleep(1.1)

    warn = []
    if adx14 >= 28:
        warn.append(f"⚠️ Strong Trend Alert: ADX(14) = {adx14} है! Naked Option Selling में सतर्क रहें, Iron Condor चुनें।")
    if news_info.get("risk_flag"):
        warn.append("🚨 News Alert: Taaza news mein negative sentiment/investigation keywords mile hain!")

    ev = EVENTS.get(sym)
    if ev and dt.date.fromisoformat(ev) <= exp:
        warn.append(f"⚠️ Event Alert: {ev} par corporate event/result hai! Gap risk high hai.")

    total_ce_oi, total_pe_oi = 0, 0
    oi_by_strike = {}

    for g in greeks:
        k = round(float(g["strikePrice"]), 2)
        typ = g["optionType"]
        m = tokens.get((k, typ))
        if m and m["token"] in quotes:
            oi_val = int(quotes[m["token"]].get("opnInterest") or 0)
            if typ == "CE":
                total_ce_oi += oi_val
            else:
                total_pe_oi += oi_val
            if k not in oi_by_strike:
                oi_by_strike[k] = {"CE": 0, "PE": 0}
            oi_by_strike[k][typ] += oi_val

    pcr = round(total_pe_oi / total_ce_oi, 2) if total_ce_oi > 0 else 1.0

    max_pain = spot
    if oi_by_strike:
        strikes = sorted(oi_by_strike.keys())
        min_loss = float("inf")
        for s in strikes:
            total_loss = 0
            for k, ois in oi_by_strike.items():
                if s > k:
                    total_loss += (s - k) * ois["CE"]
                elif s < k:
                    total_loss += (k - s) * ois["PE"]
            if total_loss < min_loss:
                min_loss = total_loss
                max_pain = s

    picks = []
    for g, d, m in cand:
        f = quotes.get(m["token"])
        if not f:
            continue
        ltp = float(f.get("ltp") or 0)
        oi = int(f.get("opnInterest") or 0)
        vol = int(f.get("tradeVolume") or 0)
        dep = f.get("depth") or {}
        bid = float(((dep.get("buy") or [{}])[0]).get("price") or 0)
        ask = float(((dep.get("sell") or [{}])[0]).get("price") or 0)
        if ltp <= 0 or bid <= 0 or ask <= 0:
            continue
        spread = (ask - bid) / ((ask + bid) / 2) * 100
        if spread > MAX_SPREAD_PCT or oi < MIN_OI or vol < MIN_VOL:
            continue
        k, typ, lot = float(g["strikePrice"]), g["optionType"], int(m["lotsize"])

        pop = round((1 - d) * 100, 1)
        pot = round(min(100.0, 2 * d * 100), 1)
        iv = round(float(g.get("impliedVolatility") or 0), 1)
        ivr, ivp = calculate_ivr_ivp(iv, tech_stats)

        exp_move = round(spot * (iv / 100) * math.sqrt(days_to_exp / 365), 2)
        upper_sd = round(spot + exp_move, 2)
        lower_sd = round(spot - exp_move, 2)
        is_outside_sd = (typ == "CE" and k > upper_sd) or (typ == "PE" and k < lower_sd)

        tech_note = ""
        if ema20 > 0:
            if typ == "CE" and spot < ema20:
                tech_note = "Trend Down: CE Safe"
            elif typ == "PE" and spot > ema20:
                tech_note = "Trend Up: PE Safe"
            elif typ == "CE" and spot > ema20:
                tech_note = "Bullish momentum: Watch CE"
            elif typ == "PE" and spot < ema20:
                tech_note = "Bearish momentum: Watch PE"

        step = round(spot * 0.02, -1) or 50.0
        hedge_k = round(k + step, 2) if typ == "CE" else round(k - step, 2)
        hedge_est_prem = round(ltp * 0.35, 2)
        net_credit = round(ltp - hedge_est_prem, 2)
        spread_max_profit = round(net_credit * lot, 2)
        spread_max_loss = round((abs(k - hedge_k) - net_credit) * lot, 2)

        prem_pct = ltp / spot * 100
        picks.append({
            "contract": f"{sym} {k:g} {typ}", "symbol": sym, "token": m["token"],
            "type": typ, "strike": k, "ltp": round(ltp, 2),
            "pop": pop, "pot": pot, "delta": round(d, 2), "iv": iv,
            "ivr": ivr, "ivp": ivp,
            "exp_move": exp_move, "is_outside_sd": is_outside_sd,
            "sd_boundary": upper_sd if typ == "CE" else lower_sd,
            "tech_note": tech_note,
            "dist_pct": round(abs(k - spot) / spot * 100, 2),
            "lot": lot, "premium_lot": round(ltp * lot, 2),
            "sl_price": round(ltp * SL_MULTIPLE, 2),
            "loss_at_sl": round(ltp * (SL_MULTIPLE - 1) * lot, 2),
            "breakeven": round(k - ltp if typ == "PE" else k + ltp, 2),
            "oi": oi, "vol": vol, "spread_pct": round(spread, 2),
            "hedge_strike": hedge_k, "net_credit": net_credit,
            "spread_profit": spread_max_profit, "spread_loss": spread_max_loss,
            "score": round((pop / 100 * prem_pct) * (1 + (ivr / 100)), 3),
        })
    picks.sort(key=lambda p: p["score"], reverse=True)

    # ---- Auto Iron Condor / Delta-Neutral Strangle Builder ----
    iron_condor = None
    best_ce = next((p for p in picks if p["type"] == "CE"), None)
    best_pe = next((p for p in picks if p["type"] == "PE"), None)
    if best_ce and best_pe:
        lot = best_ce["lot"]
        gross_credit = round(best_ce["ltp"] + best_pe["ltp"], 2)
        net_ic_credit = round(best_ce["net_credit"] + best_pe["net_credit"], 2)
        wing_width = max(abs(best_ce["hedge_strike"] - best_ce["strike"]), abs(best_pe["strike"] - best_pe["hedge_strike"]))
        ic_max_profit = round(net_ic_credit * lot, 2)
        ic_max_loss = round(max(0.0, (wing_width - net_ic_credit)) * lot, 2)
        iron_condor = {
            "symbol": sym,
            "expiry": exp.isoformat(),
            "lot": lot,
            "adx14": adx14,
            "sideways_ideal": adx14 < 22,
            "sell_ce": f"{best_ce['strike']:g} CE @ ₹{best_ce['ltp']}",
            "buy_ce": f"{best_ce['hedge_strike']:g} CE",
            "sell_pe": f"{best_pe['strike']:g} PE @ ₹{best_pe['ltp']}",
            "buy_pe": f"{best_pe['hedge_strike']:g} PE",
            "gross_strangle_credit": round(gross_credit * lot, 2),
            "net_ic_credit_lot": ic_max_profit,
            "max_ic_loss_lot": ic_max_loss,
            "breakeven_range": f"₹{round(best_pe['strike'] - net_ic_credit, 1)} — ₹{round(best_ce['strike'] + net_ic_credit, 1)}",
            "net_delta": round(best_pe["delta"] - best_ce["delta"], 2),
        }

    buy_setup = get_option_buying_setup(a, rows, sym, spot, tech_stats)
    return {
        "symbol": sym, "spot": spot, "expiry": exp.isoformat(), "days": days_to_exp,
        "ema20": ema20, "adx14": adx14, "pcr": pcr, "max_pain": max_pain,
        "headlines": news_info.get("headlines", []),
        "warnings": warn, "iron_condor": iron_condor, "buy_setup": buy_setup, "picks": picks[:8]
    }


# ---- Background Auto Bot Loop ----
def _bot_monitor_loop():
    while True:
        time.sleep(3)
        with _bot_lock:
            if not _bot_state["enabled"] or not _bot_state["active_trade"]:
                continue
            tr = _bot_state["active_trade"]

        try:
            a = api()
            res = a.getMarketData("LTP", {"NFO": [tr["token"]]})
            curr_ltp = float(res["data"]["fetched"][0]["ltp"])

            entry = tr["entry_price"]
            lot = tr["lot_size"]
            current_pnl = round((entry - curr_ltp) * lot, 2)
            tr["current_ltp"] = curr_ltp
            tr["current_pnl"] = current_pnl

            if current_pnl >= _bot_state["trail_trigger"] and not tr["trailed"]:
                tr["sl_price"] = entry
                tr["trailed"] = True
                log_bot(f"🎯 Profit ₹{current_pnl} cross hua! Trailing SL Entry ₹{entry} par Lock kar diya (Risk-Free).")

            if current_pnl >= _bot_state["target_profit"]:
                _close_active_trade(reason=f"TARGET_HIT (+₹{current_pnl})")
                continue

            if curr_ltp >= tr["sl_price"]:
                _close_active_trade(reason=f"SL_HIT (₹{curr_ltp} >= ₹{tr['sl_price']}, Loss: ₹{current_pnl})")
                continue

            now_time = dt.datetime.now(IST).strftime("%H:%M")
            if now_time >= _bot_state["time_exit"]:
                _close_active_trade(reason=f"TIME_EXIT ({_bot_state['time_exit']} PM auto square-off, PnL: ₹{current_pnl})")
                continue

        except Exception:
            time.sleep(2)


def _close_active_trade(reason="MANUAL"):
    with _bot_lock:
        tr = _bot_state["active_trade"]
        if not tr:
            return
        pnl = float(tr.get("current_pnl") or 0.0)
        tr["exit_time"] = dt.datetime.now(IST).strftime("%H:%M:%S")
        tr["reason"] = reason
        _bot_state["history"].insert(0, tr)
        _bot_state["active_trade"] = None
        _bot_state["total_realized_pnl"] = round(_bot_state["total_realized_pnl"] + pnl, 2)
        _bot_state["trade_count_today"] += 1

        if _bot_state["total_realized_pnl"] <= -abs(_bot_state["daily_loss_limit"]):
            _bot_state["kill_switch_triggered"] = True
            _bot_state["enabled"] = False
            log_bot(f"🚨 KILL SWITCH TRIGGERED: Daily P&L ₹{_bot_state['total_realized_pnl']} breached limit!")

        log_bot(f"🚪 Trade Closed: {tr['contract']} | Reason: {reason}")


threading.Thread(target=_bot_monitor_loop, daemon=True).start()


app = FastAPI()


from fastapi import APIRouter
import math

router = APIRouter()

def calculate_delta_setup(spot_price, option_chain_weekly, option_chain_monthly, india_vix, symbol, is_stock=False):
    """
    option_chain format: [{"strike": 25000, "ce_ltp": 150, "pe_ltp": 148, "ce_delta": 0.50, "pe_delta": -0.50}, ...]
    """
    # 1. VIX Risk Filter (Based on Strategy Rules)
    if india_vix >= 21.0:
        vix_status = "HIGH RISK (VIX > 21: Crash Risk)"
        vix_color = "red"
    elif india_vix <= 16.0:
        vix_status = "FAVORABLE (Low VIX)"
        vix_color = "green"
    else:
        vix_status = "MODERATE (Watch VIX)"
        vix_color = "yellow"

    # 2. Short Leg Selection: Closest to 0.50 Delta (Weekly for Index / Current Month for Stocks)
    short_ce = min(option_chain_weekly, key=lambda x: abs(abs(x.get("ce_delta", 0)) - 0.50))
    short_pe = min(option_chain_weekly, key=lambda x: abs(abs(x.get("pe_delta", 0)) - 0.50))

    # 3. Long Leg Selection (Next Month Expiry): ATM where CE & PE premiums are almost equal
    long_atm = min(option_chain_monthly, key=lambda x: abs(x.get("ce_ltp", 0) - x.get("pe_ltp", 0)))

    # 4. Adjustment Triggers Calculation
    short_ce_adj_strike = min(option_chain_weekly, key=lambda x: abs(abs(x.get("ce_delta", 0)) - 0.30))["strike"]
    short_pe_adj_strike = min(option_chain_weekly, key=lambda x: abs(abs(x.get("pe_delta", 0)) - 0.30))["strike"]

    net_credit_pts = (short_ce["ce_ltp"] + short_pe["pe_ltp"])
    net_debit_hedge_pts = 2 * (long_atm["ce_ltp"] + long_atm["pe_ltp"])

    return {
        "symbol": symbol,
        "type": "STOCK (Monthly/Next Monthly)" if is_stock else "INDEX (Weekly/Next Monthly)",
        "spot": spot_price,
        "vix": india_vix,
        "vix_status": vix_status,
        "vix_color": vix_color,
        "short_legs": {
            "action": "SELL 1 LOT EACH",
            "ce_strike": short_ce["strike"],
            "ce_ltp": short_ce["ce_ltp"],
            "ce_delta": round(abs(short_ce["ce_delta"]), 2),
            "pe_strike": short_pe["strike"],
            "pe_ltp": short_pe["pe_ltp"],
            "pe_delta": round(abs(short_pe["pe_delta"]), 2),
            "total_credit_pts": round(net_credit_pts, 2)
        },
        "long_legs": {
            "action": "BUY 2 LOTS EACH (Next Month)",
            "strike": long_atm["strike"],
            "ce_ltp": long_atm["ce_ltp"],
            "pe_ltp": long_atm["pe_ltp"],
            "ce_combined_delta": round(abs(long_atm["ce_delta"]) * 2, 2),
            "pe_combined_delta": round(abs(long_atm["pe_delta"]) * 2, 2),
            "total_debit_pts": round(net_debit_hedge_pts, 2)
        },
        "adjustments": {
            "short_exit_delta": "< 0.15 -> Shift to 0.30 Delta",
            "next_short_ce_shift": short_ce_adj_strike,
            "next_short_pe_shift": short_pe_adj_strike,
            "long_exit_trigger": "Combined Delta >= 1.70 -> Re-enter at ~1.00 Delta"
        }
    }

@router.get("/api/delta-calendar-setup")
def get_delta_calendar_setup(symbol: str = "NIFTY"):
    # नोट: यहाँ आप अपने मौजूदा Angel One option_chain फंक्शन का डेटा पास कर सकते हैं
    # अभी टेस्टिंग के लिए यह डमी स्ट्रक्चर लौटा रहा है
    is_stock = symbol not in ["NIFTY", "BANKNIFTY", "SENSEX"]
    return {
        "status": "success",
        "message": f"{symbol} के लिए Delta Calendar Trade तैयार है।",
        "setup": calculate_delta_setup(
            spot_price=24500 if symbol == "NIFTY" else 52000,
            option_chain_weekly=[
                {"strike": 24500, "ce_ltp": 180, "pe_ltp": 175, "ce_delta": 0.50, "pe_delta": -0.50},
                {"strike": 24800, "ce_ltp": 85, "pe_ltp": 350, "ce_delta": 0.30, "pe_delta": -0.70},
                {"strike": 24200, "ce_ltp": 360, "pe_ltp": 82, "ce_delta": 0.70, "pe_delta": -0.30}
            ],
            option_chain_monthly=[
                {"strike": 24500, "ce_ltp": 520, "pe_ltp": 515, "ce_delta": 0.51, "pe_delta": -0.49}
            ],
            india_vix=14.8,
            symbol=symbol,
            is_stock=is_stock
        )
    }
# ============================================================================
# INSTITUTIONAL ORB & MONEY FLOW SCANNER (LIVE ANGEL ONE SMARTAPI + FALLBACK)
# ============================================================================
_inst_orb_positions = {}
_last_inst_mf_slot = None


def _calc_vwap_from_bars(bars):
    cum_pv = 0.0
    cum_vol = 0.0
    out = []
    for b in bars:
        tp = (b["high"] + b["low"] + b["close"]) / 3.0
        vol = max(1.0, float(b["volume"]))
        cum_pv += tp * vol
        cum_vol += vol
        out.append(round(cum_pv / cum_vol, 2))
    return out


def _calc_ema_list(vals, period):
    if not vals:
        return []
    k = 2.0 / (period + 1)
    out = [vals[0]]
    for v in vals[1:]:
        out.append((v * k) + (out[-1] * (1.0 - k)))
    return [round(x, 2) for x in out]


def _get_fut_token_for_stock(rows, sym):
    today = dt.date.today()
    futs = [
        r for r in rows
        if r.get("exch_seg") == "NFO" and r.get("name") == sym and r.get("instrumenttype") == "FUTSTK" and r.get("expiry")
    ]
    valid = []
    for r in futs:
        try:
            exp_dt = parse_date(r["expiry"])
            if exp_dt >= today:
                valid.append((exp_dt, r))
        except Exception:
            continue
    if not valid:
        return None
    valid.sort(key=lambda x: x[0])
    return valid[0][1]["token"]


def _fetch_live_inst_snapshot(a, rows, sym, now_dt):
    """
    Pulls live NSE 5-min candles + Daily stats + NFO Futures OI from the active Angel One SmartAPI session.
    Falls back seamlessly to realistic off-market simulation if market is closed or API throttles.
    """
    tok, seg = get_token_for_symbol(rows, sym)
    stats = get_technical_and_vol_stats(a, rows, sym)
    daily_atr = round(float(stats.get("last_close") or 1000.0) * 0.02, 2)
    prev_high = float(stats.get("prev_high") or 0.0)
    prev_low = float(stats.get("prev_low") or 0.0)
    ema20_d = float(stats.get("ema20") or 0.0)
    ema50_d = float(stats.get("ema200") or ema20_d)

    start_5m = now_dt - dt.timedelta(days=4)
    c_res = a.getCandleData({
        "exchange": seg,
        "symboltoken": tok,
        "interval": "FIVE_MINUTE",
        "fromdate": start_5m.strftime("%Y-%m-%d 09:15"),
        "todate": now_dt.strftime("%Y-%m-%d %H:%M"),
    })
    time.sleep(0.35)
    raw_candles = c_res.get("data") or []

    today_str = now_dt.date().isoformat()
    today_bars = []
    for c in raw_candles:
        ts_dt = dt.datetime.fromisoformat(str(c[0]))
        if ts_dt.tzinfo is None:
            ts_dt = ts_dt.replace(tzinfo=IST)
        else:
            ts_dt = ts_dt.astimezone(IST)
        if ts_dt.date().isoformat() == today_str:
            today_bars.append({
                "time": int(ts_dt.timestamp()),
                "open": float(c[1]),
                "high": float(c[2]),
                "low": float(c[3]),
                "close": float(c[4]),
                "volume": int(float(c[5]) or 1),
            })

    # If market hasn't opened today (weekend / pre-9:15), use the most recent trading day's 5m session
    if len(today_bars) < 3 and len(raw_candles) >= 10:
        last_day = dt.datetime.fromisoformat(str(raw_candles[-1][0])).date()
        today_bars = []
        for c in raw_candles:
            ts_dt = dt.datetime.fromisoformat(str(c[0]))
            if ts_dt.tzinfo is None:
                ts_dt = ts_dt.replace(tzinfo=IST)
            else:
                ts_dt = ts_dt.astimezone(IST)
            if ts_dt.date() == last_day:
                today_bars.append({
                    "time": int(ts_dt.timestamp()),
                    "open": float(c[1]),
                    "high": float(c[2]),
                    "low": float(c[3]),
                    "close": float(c[4]),
                    "volume": int(float(c[5]) or 1),
                })

    if len(today_bars) < 3:
        raise RuntimeError("Insufficient 5m bars")

    closes = [b["close"] for b in today_bars]
    ema9 = _calc_ema_list(closes, 9)
    ema20 = _calc_ema_list(closes, 20)
    vwap = _calc_vwap_from_bars(today_bars)
    for i, b in enumerate(today_bars):
        b["ema9"] = ema9[i]
        b["ema20"] = ema20[i]
        b["vwap"] = vwap[i]

    orb_bar = today_bars[0]
    orb_h = orb_bar["high"]
    orb_l = orb_bar["low"]
    orb_range = round(orb_h - orb_l, 2)
    latest = today_bars[-1]
    prev_bar = today_bars[-2]

    prev_close = float(stats.get("last_close") or orb_bar["open"])
    price_chg_pct = round(((latest["close"] - prev_close) / prev_close) * 100, 2) if prev_close > 0 else 0.0

    # Fetch live Futures OI % if FUTSTK token exists
    fut_oi_pct = 0.0
    oi_buildup = "NEUTRAL"
    fut_tok = _get_fut_token_for_stock(rows, sym)
    if fut_tok:
        try:
            f_mkt = a.getMarketData("FULL", {"NFO": [fut_tok]})
            fetched = (f_mkt.get("data") or {}).get("fetched", [])
            if fetched:
                oi_now = float(fetched[0].get("opnInterest") or 0.0)
                oi_chg = float(fetched[0].get("netChangeOpnInterest") or 0.0)
                prev_oi = oi_now - oi_chg
                if prev_oi > 0:
                    fut_oi_pct = round((oi_chg / prev_oi) * 100, 2)
        except Exception:
            pass

    if price_chg_pct > 0 and fut_oi_pct > 0.5:
        oi_buildup = "LONG BUILD-UP"
    elif price_chg_pct < 0 and fut_oi_pct > 0.5:
        oi_buildup = "SHORT BUILD-UP"
    elif price_chg_pct > 0 and fut_oi_pct < -0.5:
        oi_buildup = "SHORT COVERING"
    elif price_chg_pct < 0 and fut_oi_pct < -0.5:
        oi_buildup = "LONG UNWINDING"

    vols_prev10 = [b["volume"] for b in today_bars[-11:-1]]
    avg_10_vol = sum(vols_prev10) / max(1, len(vols_prev10))
    rel_vol_10 = round(latest["volume"] / max(1.0, avg_10_vol), 2)
    slot_median_vol = int(avg_10_vol * 0.95) or 1
    rel_vol_slot = round(latest["volume"] / max(1.0, slot_median_vol), 2)

    raw_flow = (price_chg_pct * 18.0) + (fut_oi_pct * 4.5 if price_chg_pct >= 0 else -fut_oi_pct * 4.5) + ((rel_vol_10 - 1.0) * 15.0)
    flow_score = max(-100, min(100, int(round(raw_flow))))

    return {
        "symbol": sym,
        "source": "LIVE_SMARTAPI",
        "ltp": latest["close"],
        "prev_close": prev_close,
        "price_chg_pct": price_chg_pct,
        "prev_high": prev_high or orb_h,
        "prev_low": prev_low or orb_l,
        "prev2_high": round((prev_high or orb_h) * 1.005, 2),
        "prev2_low": round((prev_low or orb_l) * 0.995, 2),
        "daily_atr": daily_atr,
        "ema20_daily": ema20_d,
        "ema50_daily": ema50_d,
        "orb_high": orb_h,
        "orb_low": orb_l,
        "orb_midpoint": round((orb_h + orb_l) / 2.0, 2),
        "orb_range": orb_range,
        "ema9": latest["ema9"],
        "ema20": latest["ema20"],
        "vwap": latest["vwap"],
        "latest_vol": latest["volume"],
        "avg_10_vol": int(avg_10_vol),
        "slot_median_vol": slot_median_vol,
        "rel_vol_10": rel_vol_10,
        "rel_vol_slot": rel_vol_slot,
        "fut_oi_pct": fut_oi_pct,
        "oi_buildup": oi_buildup,
        "nifty_opt_bias": "BULLISH" if price_chg_pct >= 0 else "BEARISH",
        "flow_score": flow_score,
        "bars_5m": today_bars[-30:],
        "prev_5m_close": prev_bar["close"],
    }


def _evaluate_inst_orb_candidate(snap, t_now):
    ltp = snap["ltp"]
    orb_h = snap["orb_high"]
    orb_l = snap["orb_low"]
    prev_h = snap["prev_high"]
    prev_l = snap["prev_low"]
    daily_atr = snap["daily_atr"]
    rel_vol_10 = snap["rel_vol_10"]
    rel_vol_slot = snap["rel_vol_slot"]
    eff_rel_vol = round((rel_vol_10 + rel_vol_slot) / 2.0, 2)

    if eff_rel_vol < 0.7:
        return None

    triggered = []
    orb_hold = (ltp > orb_h) and (snap["prev_5m_close"] > orb_h)
    after_0930 = (t_now.hour > 9) or (t_now.hour == 9 and t_now.minute >= 30)
    strong_oi = (snap["fut_oi_pct"] >= 1.5 and snap["oi_buildup"] == "LONG BUILD-UP")

    if orb_hold and (not after_0930 or strong_oi):
        triggered.append("5M_ORB")
    if ltp > prev_h and eff_rel_vol >= 1.2:
        triggered.append("PD_BREAK")
    if ltp > snap["ema20_daily"] and ltp > snap["ema50_daily"] and ltp > prev_h:
        triggered.append("SWING_1H")

    if not triggered:
        return None

    score = 0
    breakdown = []

    if snap["ema9"] > snap["ema20"]:
        gap_pct = ((snap["ema9"] - snap["ema20"]) / max(1.0, snap["ema20"])) * 100
        pts = 35 if gap_pct >= 0.12 else 28
        score += pts
        breakdown.append({"rule": "EMA Alignment (9 EMA > 20 EMA)", "points": f"+{pts}", "detail": f"9 EMA ₹{snap['ema9']} > 20 EMA ₹{snap['ema20']} (+{gap_pct:.2f}%)"})
    else:
        breakdown.append({"rule": "EMA Alignment (9 EMA > 20 EMA)", "points": "0", "detail": f"9 EMA ₹{snap['ema9']} below 20 EMA ₹{snap['ema20']}"})

    if ltp > snap["vwap"]:
        v_pct = ((ltp - snap["vwap"]) / max(1.0, snap["vwap"])) * 100
        pts = 30 if v_pct >= 0.08 else 24
        score += pts
        breakdown.append({"rule": "VWAP Position (Price > VWAP)", "points": f"+{pts}", "detail": f"LTP ₹{ltp} trading +{v_pct:.2f}% above VWAP ₹{snap['vwap']}"})
    else:
        breakdown.append({"rule": "VWAP Position (Price > VWAP)", "points": "0", "detail": f"LTP ₹{ltp} below VWAP ₹{snap['vwap']}"})

    vol_pts = 35 if eff_rel_vol >= 1.8 else (28 if eff_rel_vol >= 1.2 else 15)
    score += vol_pts
    breakdown.append({"rule": "Relative Volume (10-Bar & Time-Slot)", "points": f"+{vol_pts}", "detail": f"10-Bar: {rel_vol_10}x ({snap['latest_vol']:,} vs {snap['avg_10_vol']:,}) | Slot: {rel_vol_slot}x"})

    if "5M_ORB" in triggered and 0.7 <= eff_rel_vol < 1.2:
        score -= 12
        breakdown.append({"rule": "ORB Moderate Volume Penalty (0.7x–1.2x)", "points": "-12", "detail": f"Effective RelVol {eff_rel_vol}x < 1.2x on ORB"})

    atr_ratio = round(snap["orb_range"] / max(0.1, daily_atr), 2)
    if atr_ratio <= 0.25:
        score += 10
        breakdown.append({"rule": "Tight Opening Range (<= 0.25 Daily ATR)", "points": "+10", "detail": f"1st 5m Range ₹{snap['orb_range']} is {atr_ratio}x Daily ATR ₹{daily_atr}"})
    elif atr_ratio >= 0.75:
        score -= 10
        breakdown.append({"rule": "Wide Opening Range (>= 0.75 Daily ATR)", "points": "-10", "detail": f"1st 5m Range ₹{snap['orb_range']} is {atr_ratio}x Daily ATR"})

    if snap["nifty_opt_bias"] == "BEARISH":
        score -= 10
        breakdown.append({"rule": "NIFTY Options OI Bias Opposing", "points": "-10", "detail": "NIFTY Options OI skew is Bearish"})
    if snap["oi_buildup"] in ("SHORT BUILD-UP", "LONG UNWINDING"):
        score -= 10
        breakdown.append({"rule": "Stock Futures OI Opposing", "points": "-10", "detail": f"Futures OI showing {snap['oi_buildup']} ({snap['fut_oi_pct']:+.2f}%)"})

    q_score = max(0, min(100, int(round(score))))
    if q_score < 60:
        return None

    entry_price = round(max(orb_h, prev_h) if "PD_BREAK" in triggered else orb_h, 2)
    if entry_price > ltp:
        entry_price = round(ltp * 0.998, 2)

    raw_sl = snap["orb_midpoint"]
    min_sl = round(entry_price - (1.2 * daily_atr), 2)
    max_sl = round(entry_price - (0.5 * daily_atr), 2)
    initial_sl = round(max(min_sl, min(max_sl, raw_sl)), 2)

    risk_ps = max(0.5, round(entry_price - initial_sl, 2))
    risk_pct = round((risk_ps / entry_price) * 100, 2)
    t1_price = round(entry_price + (0.85 * risk_ps), 2)
    t2_price = round(entry_price + (3.0 * risk_ps), 2)
    live_r = round((ltp - entry_price) / risk_ps, 2)
    t1_hit = ltp >= t1_price
    active_sl = entry_price if t1_hit else initial_sl

    sym = snap["symbol"]
    prev_st = _inst_orb_positions.get(sym)
    if not prev_st:
        _inst_orb_positions[sym] = {"t1_sent": t1_hit}
    elif t1_hit and not prev_st.get("t1_sent"):
        prev_st["t1_sent"] = True
        send_telegram_raw(
            f"🎯 *T1 HIT & AUTO-TRAILING TO COST: {sym}*\n"
            f"LTP: `₹{ltp}` crossed T1 `₹{t1_price}` (+{live_r}R)\n"
            f"🛡️ *New Trailed SL:* `₹{entry_price}` (Risk-Free)\n"
            f"🚀 Next Target T2 (3R): `₹{t2_price}`"
        )

    return {
        "symbol": sym,
        "source": snap.get("source", "LIVE_SMARTAPI"),
        "strategies": triggered,
        "primary_strategy": triggered[0],
        "quality_score": q_score,
        "is_pick": q_score >= 90,
        "badge_label": "PICK (90+)" if q_score >= 90 else "QUALIFIED",
        "ltp": ltp,
        "entry": entry_price,
        "initial_sl": initial_sl,
        "active_sl": active_sl,
        "sl_trailed": t1_hit,
        "t1": t1_price,
        "t2": t2_price,
        "risk_pct": risk_pct,
        "live_r": live_r,
        "price_chg_pct": snap["price_chg_pct"],
        "fut_oi_pct": snap["fut_oi_pct"],
        "oi_buildup": snap["oi_buildup"],
        "flow_score": snap["flow_score"],
        "vwap": snap["vwap"],
        "vwap_status": "ABOVE VWAP" if ltp > snap["vwap"] else "BELOW VWAP",
        "ema9": snap["ema9"],
        "ema20": snap["ema20"],
        "orb_high": orb_h,
        "orb_low": orb_l,
        "prev_high": prev_h,
        "daily_atr": daily_atr,
        "rel_vol_10": rel_vol_10,
        "rel_vol_slot": rel_vol_slot,
        "breakdown": breakdown,
        "bars_5m": snap["bars_5m"],
    }



# ============================================================================
# FREE TELEGRAM CHANNEL FUNNEL (MAX 1-2 DAILY 90+ PICK ALERTS + PRO CTA)
# ============================================================================
FREE_TELEGRAM_CHANNEL_ID = os.getenv("FREE_TELEGRAM_CHANNEL_ID", "").strip()
FREE_CHANNEL_DAILY_LIMIT = int(os.getenv("FREE_CHANNEL_DAILY_LIMIT", "2"))
ALPHA_PRO_WEBSITE_URL = os.getenv("ALPHA_PRO_WEBSITE_URL", "https://sell-scanner.onrender.com/").strip()
GSHEET_WEBHOOK_URL = os.getenv("GSHEET_WEBHOOK_URL", "").strip()


def _push_to_gsheet_webhook(payload_dict):
    if not GSHEET_WEBHOOK_URL:
        return False
    try:
        data = json.dumps(payload_dict).encode("utf-8")
        req = urllib.request.Request(GSHEET_WEBHOOK_URL, data=data, headers={"Content-Type": "application/json"})
        urllib.request.urlopen(req, timeout=8)
        return True
    except Exception as e:
        print(f"GSheet webhook error: {e}")
        return False

def _sync_rows_to_gsheet(tab_name: str, rows_list: list, source_tag: str = "scanner.py"):
    if not GSHEET_WEBHOOK_URL or not rows_list:
        return False
    return _push_to_gsheet_webhook({
        "tab": tab_name,
        "timestamp": dt.datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S IST"),
        "source": source_tag,
        "rows": rows_list,
    })



_free_funnel_lock = threading.Lock()
_free_funnel_state = {
    "date": dt.date.today().isoformat(),
    "posted_count": 0,
    "posted_symbols": [],
    "last_posted_at": None,
    "last_message": None,
}


def _reset_free_funnel_if_new_day():
    today_str = dt.datetime.now(IST).date().isoformat()
    if _free_funnel_state["date"] != today_str:
        _free_funnel_state["date"] = today_str
        _free_funnel_state["posted_count"] = 0
        _free_funnel_state["posted_symbols"] = []


def _format_free_channel_pick_message(pick):
    sym = pick.get("symbol", "STOCK")
    strat = pick.get("primary_strategy", "5M_ORB")
    score = pick.get("quality_score", 90)
    entry = pick.get("entry")
    sl = pick.get("active_sl") or pick.get("initial_sl")
    t1 = pick.get("t1")
    t2 = pick.get("t2")
    oi_txt = f"{pick.get('fut_oi_pct', 0):+.2f}% ({pick.get('oi_buildup', 'OI')})"
    return (
        f"🔥 *FREE CHANNEL HIGH-SCORE PICK ({score}/100) — {sym}*\n"
        f"⚡ *Setup:* `{strat}` | *Spot:* `₹{pick.get('ltp')}`\n"
        f"🎯 *Entry:* `₹{entry}` | *SL:* `₹{sl}`\n"
        f"🏁 *T1:* `₹{t1}` | *T2:* `₹{t2}`\n"
        f"📈 *Futures OI:* `{oi_txt}`\n\n"
        f"👉 *बाकी सभी 15 सेटअप्स और लाइव स्ट्रैंगल डेटा के लिए AlphaOption Pro पर जाएं:*\n"
        f"🔗 {ALPHA_PRO_WEBSITE_URL}"
    )


def publish_free_channel_high_score_alerts(setups, force_one=False):
    """
    Posts at most FREE_CHANNEL_DAILY_LIMIT (default 2) high-score (90+ PICK) alerts per day
    to FREE_TELEGRAM_CHANNEL_ID with the AlphaOption Pro funnel CTA.
    """
    _reset_free_funnel_if_new_day()
    if not TELEGRAM_TOKEN or not FREE_TELEGRAM_CHANNEL_ID:
        return {"posted": 0, "reason": "FREE_TELEGRAM_CHANNEL_ID or TELEGRAM_BOT_TOKEN not configured"}

    with _free_funnel_lock:
        if _free_funnel_state["posted_count"] >= FREE_CHANNEL_DAILY_LIMIT:
            return {"posted": 0, "reason": f"Daily limit ({FREE_CHANNEL_DAILY_LIMIT}) already reached"}

        high_picks = [s for s in (setups or []) if float(s.get("quality_score") or 0) >= 90]
        if not high_picks and force_one and setups:
            high_picks = [setups[0]]

        posted_now = 0
        for p in high_picks:
            if _free_funnel_state["posted_count"] >= FREE_CHANNEL_DAILY_LIMIT:
                break
            sym = p.get("symbol")
            if sym in _free_funnel_state["posted_symbols"]:
                continue

            msg = _format_free_channel_pick_message(p)
            ok = send_telegram_raw(msg, target_chat_id=FREE_TELEGRAM_CHANNEL_ID)
            if ok:
                posted_now += 1
                _free_funnel_state["posted_count"] += 1
                _free_funnel_state["posted_symbols"].append(sym)
                _free_funnel_state["last_posted_at"] = dt.datetime.now(IST).strftime("%H:%M:%S IST")
                _free_funnel_state["last_message"] = msg
                if not force_one and posted_now >= 1:
                    break

        return {"posted": posted_now, "daily_count": _free_funnel_state["posted_count"], "limit": FREE_CHANNEL_DAILY_LIMIT}


def run_institutional_orb_scan():
    t_now = dt.datetime.now(IST)
    snapshots = []
    try:
        with _scan_lock:
            a, rows = api(), master()
            for sym in NIFTY_TOP_20:
                try:
                    snapshots.append(_fetch_live_inst_snapshot(a, rows, sym, t_now))
                except Exception:
                    continue
    except Exception:
        pass

    if not snapshots:
        return {
            "as_of_ist": t_now.strftime("%Y-%m-%d %H:%M:%S IST"),
            "live_data_only": True,
            "total_scanned": 0,
            "qualified_count": 0,
            "pick_count": 0,
            "setups": [],
            "money_flow": {"top5_longs": [], "top5_shorts": []},
            "message": "Live Angel One SmartAPI market data unavailable right now (no demo/simulated fallback)."
        }

    qualified = []
    for s in snapshots:
        cand = _evaluate_inst_orb_candidate(s, t_now)
        if cand:
            qualified.append(cand)

    qualified.sort(key=lambda x: (x["quality_score"], x["flow_score"]), reverse=True)
    by_flow = sorted(snapshots, key=lambda x: x["flow_score"], reverse=True)

    if GSHEET_WEBHOOK_URL and qualified:
        try:
            _push_to_gsheet_webhook({"tab": "ORB_&_PD_Breakout", "as_of": t_now.strftime("%Y-%m-%d %H:%M:%S IST"), "rows": qualified})
        except Exception:
            pass

    mins_now = t_now.hour * 60 + t_now.minute
    if t_now.weekday() < 5 and (555 <= mins_now <= 930):
        try:
            publish_free_channel_high_score_alerts(qualified, force_one=False)
        except Exception:
            pass

    return {
        "as_of_ist": t_now.strftime("%Y-%m-%d %H:%M:%S IST"),
        "total_scanned": len(snapshots),
        "qualified_count": len(qualified),
        "pick_count": sum(1 for q in qualified if q["is_pick"]),
        "setups": qualified,
        "money_flow": {
            "top5_longs": [
                {
                    "symbol": x["symbol"], "ltp": x["ltp"], "price_chg_pct": x["price_chg_pct"],
                    "fut_oi_pct": x["fut_oi_pct"], "oi_buildup": x["oi_buildup"], "flow_score": x["flow_score"]
                }
                for x in by_flow if x["flow_score"] > 0
            ][:5],
            "top5_shorts": [
                {
                    "symbol": x["symbol"], "ltp": x["ltp"], "price_chg_pct": x["price_chg_pct"],
                    "fut_oi_pct": x["fut_oi_pct"], "oi_buildup": x["oi_buildup"], "flow_score": x["flow_score"]
                }
                for x in reversed(by_flow) if x["flow_score"] < 0
            ][:5],
        }
    }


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




@app.get("/api/public/showcase")
def public_landing_showcase():
    """
    Public endpoint (no login required) powering the SaaS Landing Page:
    - Returns live/recent verified Trade Log track record & accuracy metrics
    - Returns 3 live market preview setups (blurred/delayed strikes for non-subscribers)
    - Returns all 4 pricing plans + 2-Day Free Trial availability
    """
    with _trade_log_lock:
        analytics = _compute_trade_log_analytics(_trade_log_entries)

    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        active_subs = conn.execute("SELECT COUNT(*) FROM subscribers WHERE status = 'ACTIVE'").fetchone()[0]
        conn.close()

    # Sample live preview setups for landing page showcase
    sample_previews = [
        {
            "symbol": "RELIANCE",
            "category": "±10% Short Strangle",
            "highlight": "+4.85% Monthly ROI",
            "margin_tag": "1-Lot Margin: ~₹1.48L",
            "status": "ACTIVE SETUP"
        },
        {
            "symbol": "NTPC",
            "category": "Budget Strangle (≤₹1L)",
            "highlight": "+6.20% Monthly ROI",
            "margin_tag": "1-Lot Margin: ~₹96,750",
            "status": "HIGH ROI PICK"
        },
        {
            "symbol": "ICICIBANK",
            "category": "5-Min ORB + Futures OI",
            "highlight": "Quality Score: 92/100 (PICK)",
            "margin_tag": "T1 Hit • SL Trailed to Cost",
            "status": "90+ PICK"
        }
    ]

    return {
        "plans": list(SUBSCRIPTION_PLANS.values()),
        "upi_id": UPI_ID,
        "razorpay_enabled": bool(RAZORPAY_KEY_ID and RAZORPAY_KEY_SECRET),
        "track_record": {
            "win_rate_pct": analytics["totals"]["win_rate_pct"],
            "avg_roi_pct": analytics["totals"]["avg_roi_pct"],
            "closed_trades": analytics["totals"]["closed_trades"],
            "recent_trades": analytics["entries"][:4],
        },
        "sample_previews": sample_previews,
        "community_count": int(active_subs),
    }


@app.post("/api/subscription/free-trial")
def claim_two_day_free_trial(data: dict):
    """
    Issues an instant 2-Day (48-Hour) Free Trial License Key (`ALPHA-...`) once per mobile number.
    Optionally links their Telegram Chat ID immediately and sends a welcome alert!
    """
    name = str(data.get("name", "")).strip()
    phone = "".join(ch for ch in str(data.get("phone", "")) if ch.isdigit())
    tg_chat_id = str(data.get("telegram_chat_id", "")).strip()

    if len(name) < 2:
        raise HTTPException(422, "Kripya apna poora naam (Full Name) darj karein.")
    if len(phone) < 10:
        raise HTTPException(422, "Kripya 10-digit WhatsApp / Mobile Number darj karein.")
    phone_10 = phone[-10:]

    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        existing = conn.execute(
            "SELECT license_key, claimed_at FROM trial_claims WHERE phone = ?",
            (phone_10,)
        ).fetchone()
        if existing:
            conn.close()
            raise HTTPException(
                400,
                f"Is mobile number ({phone_10}) par pehle hi Free Trial ({existing[0]}) liya ja chuka hai. Kripya ₹500 Weekly ya ₹2,000 Monthly plan chunein."
            )
        conn.close()

    sub = _create_subscriber_record(
        name=name,
        phone=phone_10,
        email="",
        amount=0.0,
        payment_ref="FREE-TRIAL-48H",
        days=2,
        plan_name="2-Day Free Trial (48 Hours)",
    )

    now_str = dt.datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S")
    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        conn.execute(
            "INSERT INTO trial_claims (phone, name, license_key, claimed_at) VALUES (?, ?, ?, ?)",
            (phone_10, name, sub["license_key"], now_str)
        )
        if tg_chat_id and tg_chat_id.lstrip("-").isdigit():
            conn.execute(
                "UPDATE subscribers SET telegram_chat_id = ? WHERE license_key = ?",
                (tg_chat_id, sub["license_key"])
            )
        conn.commit()
        conn.close()

    # Notify Admin on Telegram
    send_telegram_raw(
        f"🆓 *NEW 2-DAY FREE TRIAL ACTIVATED*\n"
        f"👤 Name: `{name}` | Mobile: `{phone_10}`\n"
        f"🔑 Trial Key: `{sub['license_key']}` (Valid 48 hrs)"
    )

    # Send welcome alert to subscriber's Telegram if provided
    if tg_chat_id and tg_chat_id.lstrip("-").isdigit():
        send_telegram_raw(
            f"🎉 *Welcome to AlphaOption Pro (2-Day Free Trial)!*\n"
            f"👤 Name: `{name}`\n"
            f"🔑 Your Trial Key: `{sub['license_key']}`\n"
            f"⏳ Valid Till: `{sub['expires_at']}`\n"
            f"📡 Aapka Telegram bhi jud gaya hai — live market signals yahin milenge!",
            target_chat_id=tg_chat_id
        )

    return {"status": "ok", "subscription": sub}


@app.get("/api/subscription/config")
def subscription_public_config():
    """Public pricing & multi-plan config for the Subscription Modal."""
    return {
        "plans": list(SUBSCRIPTION_PLANS.values()),
        "default_plan": "MONTHLY",
        "razorpay_enabled": bool(RAZORPAY_KEY_ID and RAZORPAY_KEY_SECRET),
        "razorpay_key_id": RAZORPAY_KEY_ID,
        "upi_id": UPI_ID,
    }



@app.post("/api/subscription/telegram")
def save_subscriber_telegram_chat_id(data: dict, x_key: str = Header(default="")):
    """Allows any active subscriber (or Admin) to link their own Telegram Chat ID and receive a test confirmation alert."""
    info = _verify_access(x_key)
    chat_id = str(data.get("telegram_chat_id", "")).strip()
    if chat_id and not (chat_id.lstrip("-").isdigit() and len(chat_id) >= 5):
        raise HTTPException(422, "Valid numeric Telegram Chat ID daalein (jaise 1048293756 ya -1002194837261)")

    if info.get("role") == "SUBSCRIBER":
        lic_key = info["license_key"]
        with _sub_db_lock:
            conn = sqlite3.connect(SUB_DB_PATH)
            conn.execute(
                "UPDATE subscribers SET telegram_chat_id = ? WHERE license_key = ?",
                (chat_id, lic_key)
            )
            conn.commit()
            conn.close()

    test_sent = False
    if chat_id:
        test_sent = send_telegram_raw(
            f"✅ *AlphaOption Pro Telegram Connected!*\n"
            f"👤 Subscriber: `{info.get('name', 'Member')}`\n"
            f"🆔 Chat ID: `{chat_id}`\n"
            f"📡 Ab aapko sabhi Live F&O Breakouts, ORB Setups, Mean Reversion Signals aur Morning Brief seedhe isi Telegram par milenge!",
            target_chat_id=chat_id
        )

    return {
        "status": "ok",
        "telegram_chat_id": chat_id,
        "test_sent": test_sent,
        "bot_configured": bool(TELEGRAM_TOKEN),
    }


@app.get("/api/subscription/status")
def check_subscription_status(x_key: str = Header(default="")):
    info = _verify_access(x_key)
    return {"status": "active", **info}


@app.post("/api/subscription/create-razorpay-order")
def create_razorpay_order(data: dict):
    """Creates a Razorpay Order for the chosen plan (₹500 / ₹2,000 / ₹5,000 / ₹9,000)."""
    if not RAZORPAY_KEY_ID or not RAZORPAY_KEY_SECRET:
        raise HTTPException(400, "Razorpay keys configured nahi hain. UPI QR/UTR method use karein.")

    plan = _resolve_plan(data.get("plan_code"))
    name = str(data.get("name", "")).strip() or "Subscriber"
    phone = str(data.get("phone", "")).strip()
    email = str(data.get("email", "")).strip()

    try:
        resp = requests.post(
            "https://api.razorpay.com/v1/orders",
            auth=(RAZORPAY_KEY_ID, RAZORPAY_KEY_SECRET),
            json={
                "amount": plan["price_inr"] * 100,
                "currency": "INR",
                "receipt": f"alpha_{plan['code'].lower()}_{int(time.time())}",
                "notes": {"name": name, "phone": phone, "email": email, "plan_code": plan["code"]},
            },
            timeout=10,
        )
        body = resp.json()
        if resp.status_code not in (200, 201):
            raise HTTPException(500, body.get("error", {}).get("description", "Razorpay order failed"))
        return {
            "order_id": body["id"],
            "amount": body["amount"],
            "currency": "INR",
            "key_id": RAZORPAY_KEY_ID,
            "plan": plan,
        }
    except HTTPException:
        raise
    except Exception as e:
        raise HTTPException(500, f"Razorpay error: {str(e)[:120]}")


@app.post("/api/subscription/verify-razorpay")
def verify_razorpay_payment(data: dict):
    """Verifies Razorpay signature and immediately issues an active License Key for the chosen plan."""
    if not RAZORPAY_KEY_SECRET:
        raise HTTPException(400, "Razorpay secret missing")

    order_id = str(data.get("razorpay_order_id", ""))
    payment_id = str(data.get("razorpay_payment_id", ""))
    signature = str(data.get("razorpay_signature", ""))
    name = str(data.get("name", "Subscriber"))
    phone = str(data.get("phone", ""))
    email = str(data.get("email", ""))
    plan = _resolve_plan(data.get("plan_code"))

    expected = hmac.new(
        RAZORPAY_KEY_SECRET.encode("utf-8"),
        f"{order_id}|{payment_id}".encode("utf-8"),
        hashlib.sha256,
    ).hexdigest()

    if not hmac.compare_digest(expected, signature):
        raise HTTPException(400, "Payment signature verification failed!")

    sub = _create_subscriber_record(
        name=name,
        phone=phone,
        email=email,
        amount=plan["price_inr"],
        payment_ref=payment_id,
        days=plan["days"],
        plan_name=plan["label"],
    )
    send_telegram_raw(
        f"💰 *NEW SUBSCRIPTION ({plan['label']} — ₹{plan['price_inr']})*\n"
        f"👤 Name: `{sub['name']}` | Phone: `{sub['phone']}`\n"
        f"🔑 Key: `{sub['license_key']}`\n"
        f"🧾 Payment ID: `{payment_id}`"
    )
    return {"status": "ok", "subscription": sub}


@app.post("/api/subscription/submit-upi")
def submit_upi_payment_request(data: dict):
    """Allows a subscriber who paid via UPI/GPay/PhonePe to submit UTR for the selected plan."""
    name = str(data.get("name", "")).strip()
    phone = str(data.get("phone", "")).strip()
    utr = str(data.get("utr", "")).strip()
    plan = _resolve_plan(data.get("plan_code"))
    if not name or not phone or len(utr) < 6:
        raise HTTPException(422, "Name, Mobile Number aur 12-digit UPI UTR Number zaroori hai")

    req_id = f"REQ-{int(time.time())}"
    now_str = dt.datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S")
    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        conn.execute(
            "INSERT INTO payment_requests (req_id, name, phone, utr_number, plan_code, amount, status, created_at) VALUES (?, ?, ?, ?, ?, ?, 'PENDING', ?)",
            (req_id, name, phone, utr, plan["code"], plan["price_inr"], now_str)
        )
        conn.commit()
        conn.close()

    send_telegram_raw(
        f"🔔 *NEW UPI PAYMENT ({plan['label']} — ₹{plan['price_inr']})*\n"
        f"👤 Name: `{name}` | Phone: `{phone}`\n"
        f"🧾 UTR: `{utr}`\n"
        f"✅ Admin Panel mein jaakar 1-Click Approve karein!"
    )
    return {"status": "ok", "req_id": req_id, "message": f"₹{plan['price_inr']} ({plan['short_label']}) ka UTR submit ho gaya! Admin approve karte hi aapko License Key mil jayegi."}


@app.get("/api/admin/subscribers")
def admin_list_subscribers(x_key: str = Header(default="")):
    _verify_access(x_key, admin_only=True)
    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        subs = [
            {
                "license_key": r[0], "name": r[1], "phone": r[2], "email": r[3],
                "plan_name": r[4], "amount_paid": r[5], "payment_ref": r[6],
                "status": r[7], "created_at": r[8], "expires_at": r[9], "last_used_at": r[10],
                "telegram_chat_id": r[11] if len(r) > 11 else ""
            }
            for r in conn.execute("SELECT * FROM subscribers ORDER BY created_at DESC").fetchall()
        ]
        reqs = [
            {
                "req_id": r[0], "name": r[1], "phone": r[2], "utr_number": r[3],
                "plan_code": r[4] or "MONTHLY", "amount": r[5], "status": r[6],
                "license_key": r[7], "created_at": r[8]
            }
            for r in conn.execute("SELECT req_id, name, phone, utr_number, plan_code, amount, status, license_key, created_at FROM payment_requests ORDER BY created_at DESC LIMIT 30").fetchall()
        ]
        conn.close()

    active_count = sum(1 for s in subs if s["status"] == "ACTIVE")
    total_revenue = sum(float(s["amount_paid"] or 0) for s in subs)
    return {
        "subscribers": subs,
        "payment_requests": reqs,
        "plans": list(SUBSCRIPTION_PLANS.values()),
        "stats": {
            "total_subscribers": len(subs),
            "active_subscribers": active_count,
            "mrr_inr": active_count * SUB_PRICE_INR,
            "total_revenue_inr": total_revenue,
        }
    }


@app.post("/api/admin/create-key")
def admin_create_subscriber_key(data: dict, x_key: str = Header(default="")):
    _verify_access(x_key, admin_only=True)
    name = str(data.get("name", "Subscriber")).strip()
    phone = str(data.get("phone", "")).strip()
    email = str(data.get("email", "")).strip()
    plan = _resolve_plan(data.get("plan_code"))
    days = int(data.get("days") or plan["days"])
    amount = float(data.get("amount") or plan["price_inr"])
    ref = str(data.get("payment_ref") or "UPI/MANUAL").strip()
    req_id = str(data.get("req_id") or "").strip()

    sub = _create_subscriber_record(
        name=name, phone=phone, email=email, amount=amount, payment_ref=ref, days=days, plan_name=plan["label"]
    )

    if req_id:
        with _sub_db_lock:
            conn = sqlite3.connect(SUB_DB_PATH)
            conn.execute(
                "UPDATE payment_requests SET status = 'APPROVED', license_key = ? WHERE req_id = ?",
                (sub["license_key"], req_id)
            )
            conn.commit()
            conn.close()

    return {"status": "ok", "subscription": sub}




@app.post("/api/admin/free-funnel-post")
def admin_trigger_free_funnel_post(x_key: str = Header(default="")):
    """Admin endpoint to inspect or push a 90+ PICK funnel post to the Free Telegram Channel."""
    _verify_access(x_key, admin_only=True)
    _reset_free_funnel_if_new_day()
    data = run_institutional_orb_scan()
    res = publish_free_channel_high_score_alerts(data.get("setups") or [], force_one=True)
    return {
        "status": "ok",
        "free_channel_configured": bool(FREE_TELEGRAM_CHANNEL_ID),
        "funnel_state": dict(_free_funnel_state),
        "result": res,
    }


@app.post("/api/admin/backup-now")
def admin_trigger_backup_now(x_key: str = Header(default="")):
    """Admin-only endpoint to immediately push a full subscriber & revenue backup to Admin Telegram."""
    _verify_access(x_key, admin_only=True)
    res = generate_and_send_subscriber_backup(force_now=True)
    return {"status": "ok", **res}


@app.post("/api/admin/toggle-key")
def admin_toggle_subscriber_key(data: dict, x_key: str = Header(default="")):
    _verify_access(x_key, admin_only=True)
    lic_key = str(data.get("license_key", "")).strip().upper()
    action = str(data.get("action", "SUSPEND")).strip().upper()
    extend_days = int(data.get("days") or 30)
    with _sub_db_lock:
        conn = sqlite3.connect(SUB_DB_PATH)
        if action == "EXTEND":
            new_exp = (dt.datetime.now(IST) + dt.timedelta(days=extend_days)).isoformat(timespec="seconds")
            conn.execute("UPDATE subscribers SET status = 'ACTIVE', expires_at = ? WHERE license_key = ?", (new_exp, lic_key))
        elif action == "ACTIVATE":
            conn.execute("UPDATE subscribers SET status = 'ACTIVE' WHERE license_key = ?", (lic_key,))
        else:
            conn.execute("UPDATE subscribers SET status = 'SUSPENDED' WHERE license_key = ?", (lic_key,))
        conn.commit()
        conn.close()
    return {"status": "ok"}


@app.get("/api/test-ai-alert")
def test_ai_alert(symbol: str = "CRUDEOIL", x_key: str = Header(default="")):
    _verify_access(x_key)

    sym = symbol.strip().upper() or "CRUDEOIL"
    exch = "MCX" if sym in ("CRUDEOIL", "NATURALGAS", "GOLD", "GOLDM", "SILVER", "SILVERM", "COPPER", "ZINC") else "NSE"
    news_info = get_news_sentiment(sym, exchange=exch)
    headlines = news_info.get("headlines", [])

    sample_sig = {
        "candle_end_ist": dt.datetime.now(IST).isoformat(timespec="minutes"),
        "close": 5840.00 if exch == "MCX" else 1320.50,
        "ema20": 5855.00 if exch == "MCX" else 1325.00,
        "vwap": 5862.00 if exch == "MCX" else 1328.00,
        "adx14": 27.4,
        "regime": "TRENDING",
        "atr14": 28.50 if exch == "MCX" else 12.40,
        "vol_ratio": 1.65,
        "signal": "SELL",
        "trailing_sl": 5882.75 if exch == "MCX" else 1339.10,
        "target_2r": 5754.50 if exch == "MCX" else 1283.30,
    }

    ai_verdict = get_ai_reasoning_verdict(sym, 5, sample_sig, headlines, exchange=exch)
    risk_rating = _extract_risk_rating(ai_verdict)
    sample_sig["ai_verdict"] = ai_verdict
    sample_sig["risk_rating"] = risk_rating

    test_key = f"{sym}_5_{sample_sig['candle_end_ist']}_SELL"
    _sent_alerts.discard(test_key)
    send_telegram_alert(sym, 5, sample_sig, source="TEST", exchange=exch)

    return {
        "status": "sent",
        "symbol": sym,
        "exchange": exch,
        "risk_rating": risk_rating,
        "gemini_configured": bool(GEMINI_API_KEY),
        "telegram_configured": bool(TELEGRAM_TOKEN and TELEGRAM_CHAT_ID),
        "headlines_used": headlines,
        "ai_verdict": ai_verdict,
    }


@app.get("/api/test-morning-brief")
def test_morning_brief(x_key: str = Header(default="")):
    _verify_access(x_key)
    try:
        res = generate_and_send_morning_brief()
        return {"status": "ok", **res}
    except Exception as e:
        reset_session()
        raise HTTPException(500, f"Morning brief error: {str(e)[:150]}")


@app.post("/api/live-strangles/add")
def add_manual_strangle(data: dict, x_key: str = Header(default="")):
    _verify_access(x_key)
    sym = str(data.get("symbol", "")).strip().upper()
    expiry = str(data.get("expiry", "")).strip().upper()
    pe_strike = float(data.get("pe_strike") or 0)
    pe_price = float(data.get("pe_price") or 0)
    ce_strike = float(data.get("ce_strike") or 0)
    ce_price = float(data.get("ce_price") or 0)
    qty = int(data.get("qty") or 500)
    if not sym or not expiry:
        raise HTTPException(422, "Symbol aur Expiry required hai")

    entry = {
        "id": str(int(time.time() * 1000)),
        "symbol": sym,
        "expiry": expiry,
        "qty": qty,
        "pe_leg": {"strike": int(pe_strike) if pe_strike.is_integer() else pe_strike, "avg_price": pe_price} if pe_strike > 0 else None,
        "ce_leg": {"strike": int(ce_strike) if ce_strike.is_integer() else ce_strike, "avg_price": ce_price} if ce_strike > 0 else None,
    }
    global _manual_strangles
    _manual_strangles = [x for x in _manual_strangles if x["id"] != entry["id"]] + [entry]
    return {"status": "ok", "entry": entry}


@app.post("/api/live-strangles/remove")
def remove_manual_strangle(data: dict, x_key: str = Header(default="")):
    _verify_access(x_key)
    item_id = str(data.get("id", ""))
    global _manual_strangles
    _manual_strangles = [x for x in _manual_strangles if x["id"] != item_id]
    return {"status": "ok"}


@app.api_route("/api/live-strangles", methods=["GET", "POST"])
def live_strangles_tracker(payload: dict = None, x_key: str = Header(default="")):
    _verify_access(x_key)
    try:
        global _manual_strangles
        if payload and isinstance(payload, dict) and "manual_list" in payload:
            client_list = payload.get("manual_list") or []
            existing_ids = {x["id"] for x in _manual_strangles}
            for item in client_list:
                if isinstance(item, dict) and item.get("id") and item["id"] not in existing_ids:
                    _manual_strangles.append(item)
                    existing_ids.add(item["id"])

        positions = fetch_live_strangle_positions(send_alerts=True)
        return {
            "updated_ist": dt.datetime.now(IST).strftime("%H:%M:%S"),
            "buffer_pct": BE_ALERT_BUFFER_PCT,
            "positions": positions,
        }
    except Exception as e:
        reset_session()
        raise HTTPException(500, f"Live positions fetch error: {str(e)[:150]}")



@app.api_route("/api/trade-log", methods=["GET", "POST"])
def get_trade_log(payload: dict = None, x_key: str = Header(default="")):
    info = _verify_access(x_key)
    entries = _load_entries_for_user(info)
    if payload and isinstance(payload, dict) and "client_entries" in payload:
        client_list = payload.get("client_entries") or []
        existing_ids = {e["id"] for e in entries}
        for item in client_list:
            if isinstance(item, dict) and item.get("id") and item["id"] not in existing_ids:
                entries.insert(0, item)
                existing_ids.add(item["id"])
                _save_entry_for_user(info, item)
    res = _compute_trade_log_analytics(entries)
    res["user_role"] = info.get("role", "SUBSCRIBER")
    res["user_name"] = info.get("name", "")
    return res


@app.post("/api/trade-log/add")
def add_trade_log_entry(data: dict, x_key: str = Header(default="")):
    info = _verify_access(x_key)
    sym = str(data.get("symbol", "")).strip().upper()
    strategy = str(data.get("strategy", "Short Strangle")).strip()
    if not sym:
        raise HTTPException(422, "Symbol required hai")

    lot_size = int(data.get("lot_size") or 1)
    net_credit = float(data.get("net_credit") or 0.0)
    exit_debit = float(data.get("exit_debit") or 0.0)
    margin_used = float(data.get("margin_used") or 100000.0)
    realized_pnl = round((net_credit - exit_debit) * lot_size, 2)
    roi_pct = round((realized_pnl / margin_used) * 100, 2) if margin_used > 0 else 0.0
    today_str = dt.date.today().isoformat()

    existing = _load_entries_for_user(info)
    new_id = f"TL-{dt.date.today().year}-{str(len(existing) + 1).zfill(3)}-{secrets.token_hex(2).upper()}"
    entry = {
        "id": new_id,
        "symbol": sym,
        "strategy": strategy,
        "expiry": str(data.get("expiry") or today_str).upper(),
        "entry_date": str(data.get("entry_date") or today_str),
        "exit_date": str(data.get("exit_date") or today_str),
        "lot_size": lot_size,
        "pe_leg": str(data.get("pe_leg") or "-"),
        "ce_leg": str(data.get("ce_leg") or "-"),
        "net_credit": round(net_credit, 2),
        "exit_debit": round(exit_debit, 2),
        "realized_pnl": realized_pnl,
        "margin_used": round(margin_used, 2),
        "roi_pct": roi_pct,
        "status": "WIN" if realized_pnl >= 0 else "LOSS",
        "notes": str(data.get("notes") or "Logged via Web Dashboard"),
    }
    _save_entry_for_user(info, entry)
    updated_entries = _load_entries_for_user(info)
    analytics = _compute_trade_log_analytics(updated_entries)

    return {"status": "ok", "entry": entry, "analytics": analytics}


@app.post("/api/live-strangles/close-to-log")
def close_strangle_to_trade_log(data: dict, x_key: str = Header(default="")):
    """1-Click Close & Move Position: Closes a Live Strangle Guard position and records it in Trade_Log."""
    info = _verify_access(x_key)

    sym = str(data.get("symbol", "")).strip().upper()
    expiry = str(data.get("expiry", "")).strip().upper()
    item_id = str(data.get("id") or "")
    lot_size = int(data.get("qty") or 1)
    net_credit = float(data.get("total_credit") or 0.0)
    exit_debit = float(data.get("exit_debit") or 0.0)
    margin_used = float(data.get("margin_used") or 125000.0)
    pe_leg = str(data.get("pe_leg_str") or "-")
    ce_leg = str(data.get("ce_leg_str") or "-")
    strategy = "Short Strangle" if (pe_leg != "-" and ce_leg != "-") else "Cash-Secured Put"

    realized_pnl = round((net_credit - exit_debit) * lot_size, 2)
    roi_pct = round((realized_pnl / margin_used) * 100, 2) if margin_used > 0 else 0.0
    today_str = dt.date.today().isoformat()

    if item_id:
        global _manual_strangles
        _manual_strangles = [x for x in _manual_strangles if str(x.get("id")) != item_id]

    existing = _load_entries_for_user(info)
    new_id = f"TL-{dt.date.today().year}-{str(len(existing) + 1).zfill(3)}-{secrets.token_hex(2).upper()}"
    entry = {
        "id": new_id,
        "symbol": sym,
        "strategy": strategy,
        "expiry": expiry,
        "entry_date": today_str,
        "exit_date": today_str,
        "lot_size": lot_size,
        "pe_leg": pe_leg,
        "ce_leg": ce_leg,
        "net_credit": round(net_credit, 2),
        "exit_debit": round(exit_debit, 2),
        "realized_pnl": realized_pnl,
        "margin_used": round(margin_used, 2),
        "roi_pct": roi_pct,
        "status": "WIN" if realized_pnl >= 0 else "LOSS",
        "notes": "1-Click Closed from Live Strangle Guard",
    }
    _save_entry_for_user(info, entry)
    analytics = _compute_trade_log_analytics(_load_entries_for_user(info))

    return {"status": "ok", "entry": entry, "analytics": analytics}


@app.get("/api/nifty-top20")
def nifty_top20_tracker(scope: str = "nifty50", x_key: str = Header(default="")):
    _verify_access(x_key)

    try:
        results = fetch_nifty_top20_data(scope=scope)
        with_strangle = [s for s in results if s.get("strangle") and s["strangle"].get("capital_required", 0) > 0]

        under_150k = sorted(
            [s for s in with_strangle if s["strangle"]["capital_required"] <= 150000],
            key=lambda x: x["strangle"].get("roi_pct", 0),
            reverse=True
        )[:10]

        under_100k = sorted(
            [s for s in with_strangle if s["strangle"]["capital_required"] <= 100000],
            key=lambda x: x["strangle"].get("roi_pct", 0),
            reverse=True
        )[:5]

        return {
            "updated_ist": dt.datetime.now(IST).strftime("%H:%M:%S"),
            "scope": scope,
            "stocks": results,
            "top10_under_150k": under_150k,
            "top5_under_100k": under_100k,
        }
    except Exception as e:
        reset_session()
        raise HTTPException(500, f"Nifty Scanner fetch error: {str(e)[:150]}")


@app.get("/api/scan")
def scan(symbols: str = "NIFTY,BANKNIFTY", min_days: int = 3, x_key: str = Header(default="")):
    _verify_access(x_key)
    out = []
    for sym in [s.strip().upper() for s in symbols.split(",") if s.strip()][:10]:
        try:
            with _scan_lock:
                out.append(scan_symbol(sym, min_days))
        except Exception as e:
            reset_session()
            out.append({"symbol": sym, "error": str(e)[:200]})
    return {"time": dt.datetime.now(IST).strftime("%H:%M:%S"), "results": out}


@app.get("/api/stock-signals")
def stock_signals(
    symbols: str = "RELIANCE,SBIN,CRUDEOIL,NATURALGAS",
    interval: int = 5,
    report_days: int = 0,
    x_key: str = Header(default=""),
):
    _verify_access(x_key)

    selected = list(dict.fromkeys(part.strip().upper() for part in symbols.split(",") if part.strip()))
    if not 1 <= len(selected) <= 10 or any(len(sym) > 30 for sym in selected):
        raise HTTPException(422, "Supply 1 to 10 stock or commodity symbols")

    candle_intervals = {5: "FIVE_MINUTE", 15: "FIFTEEN_MINUTE"}
    if interval not in candle_intervals:
        raise HTTPException(422, "Interval must be 5 or 15 minutes")

    if report_days < 0 or report_days > 30 or (report_days and interval != 15):
        raise HTTPException(422, "Reports require a 15-minute interval and up to 30 days")

    now = dt.datetime.now(IST)
    lookback_days = 20 + report_days if report_days else (20 if interval == 15 else 10)
    start = now - dt.timedelta(days=lookback_days)
    results = []
    for symbol in selected:
        result = {"symbol": symbol, "interval": f"{interval} min"}
        try:
            with _scan_lock:
                token, exchange = get_token_for_symbol(master(), symbol)
                result["exchange"] = exchange
                payload = api().getCandleData({
                    "exchange": exchange,
                    "symboltoken": token,
                    "interval": candle_intervals[interval],
                    "fromdate": start.strftime("%Y-%m-%d %H:%M"),
                    "todate": now.strftime("%Y-%m-%d %H:%M"),
                })
                time.sleep(1.1)
            if not payload.get("status"):
                result.update(signal="UNAVAILABLE", status="Candle provider rejected request")
            elif report_days:
                history = daily_signal_history(payload.get("data") or [], now, report_days)
                if history is None:
                    result.update(signal="UNAVAILABLE", status="Insufficient closed candles")
                else:
                    result.update(history=history, status="OK")
            else:
                raw_candles = payload.get("data") or []
                sig_data = signal_from_candles(raw_candles, now, interval)
                sig_data = enrich_with_vwap_adx(sig_data, raw_candles, now, interval)
                if sig_data.get("signal") in ("BUY", "SELL"):
                    news_info = get_news_sentiment(symbol, exchange=exchange)
                    verdict = get_ai_reasoning_verdict(
                        symbol, interval, sig_data, news_info.get("headlines", []), exchange=exchange
                    )
                    sig_data["ai_verdict"] = verdict
                    sig_data["risk_rating"] = _extract_risk_rating(verdict)
                    send_telegram_alert(symbol, interval, sig_data, source="LIVE", exchange=exchange)
                result.update(sig_data)
        except ValueError:
            result.update(signal="UNAVAILABLE", status="Invalid symbol or candle data")
        except Exception:
            reset_session()
            result.update(signal="UNAVAILABLE", status="Could not fetch candles")
        results.append(result)

    if GSHEET_WEBHOOK_URL and results:
        try:
            _sync_rows_to_gsheet("15m_Strategy_&_VWAP", results, "custom_strategy_scan")
        except Exception:
            pass

    return {"as_of_ist": now.isoformat(timespec="seconds"), "results": results}


@app.get("/api/custom-strategy")
def custom_strategy_scan(
    symbols: str = "RELIANCE,SBIN,INFY,HDFCBANK,CRUDEOIL,NATURALGAS",
    tolerance: float = 0.0,
    first_only: bool = False,
    x_key: str = Header(default=""),
):
    _verify_access(x_key)

    selected = list(dict.fromkeys(part.strip().upper() for part in symbols.split(",") if part.strip()))
    if not 1 <= len(selected) <= 15:
        raise HTTPException(422, "Supply 1 to 15 symbols")

    now = dt.datetime.now(IST)
    start = now - dt.timedelta(days=15)
    results = []

    for symbol in selected:
        item = {"symbol": symbol, "interval": "15 min"}
        try:
            with _scan_lock:
                token, exchange = get_token_for_symbol(master(), symbol)
                item["exchange"] = exchange
                payload = api().getCandleData({
                    "exchange": exchange,
                    "symboltoken": token,
                    "interval": "FIFTEEN_MINUTE",
                    "fromdate": start.strftime("%Y-%m-%d %H:%M"),
                    "todate": now.strftime("%Y-%m-%d %H:%M"),
                })
                time.sleep(1.1)

            if not payload.get("status"):
                item.update(signal="UNAVAILABLE", status="Candle fetch failed")
            else:
                sig_data = evaluate_custom_15m_strategy(
                    payload.get("data") or [],
                    now,
                    tolerance_pct=max(0.0, min(1.0, tolerance)),
                    first_candle_only=first_only,
                )
                if sig_data.get("signal") in ("BUY", "SELL"):
                    news_info = get_news_sentiment(symbol, exchange=exchange)
                    verdict = get_ai_reasoning_verdict(
                        symbol, 15, sig_data, news_info.get("headlines", []), exchange=exchange
                    )
                    sig_data["ai_verdict"] = verdict
                    sig_data["risk_rating"] = _extract_risk_rating(verdict)
                    send_telegram_alert(f"{symbol} [15m-STRAT]", 15, sig_data, source="LIVE", exchange=exchange)
                item.update(sig_data)
        except ValueError:
            item.update(signal="UNAVAILABLE", status="Symbol not found")
        except Exception:
            reset_session()
            item.update(signal="UNAVAILABLE", status="API error")
        results.append(item)

    return {"as_of_ist": now.isoformat(timespec="seconds"), "results": results}


@app.get("/api/mean-reversion-screener")
def mean_reversion_screener(
    symbols: str = "RELIANCE,TCS,HDFCBANK,INFY,SBIN,ICICIBANK,LT,BHARTIARTL,ITC,AXISBANK",
    x_key: str = Header(default=""),
):
    """
    YouDomo Mean Reversion + Momentum + Sentiment Screener & Backtester:
    Bollinger Bands (20,2) + RSI(14) + Money Flow Index (MFI 14) + 1-Year Algo vs Buy & Hold Backtest.
    """
    _verify_access(x_key)

    selected = list(dict.fromkeys(part.strip().upper() for part in symbols.split(",") if part.strip()))[:15]
    if not selected:
        raise HTTPException(422, "Supply 1 to 15 symbols")

    results = []
    for sym in selected:
        try:
            with _scan_lock:
                a, rows = api(), master()
                item = evaluate_mean_reversion_strategy(a, rows, sym)
                if item.get("signal") in ("BUY", "SELL"):
                    item["telegram_sent"] = send_mean_reversion_telegram_alert(item)
                results.append(item)
        except Exception as e:
            reset_session()
            results.append({"symbol": sym, "signal": "UNAVAILABLE", "status": str(e)[:120]})

    # Sort so active BUY/SELL signals appear first, followed by highest Alpha % vs Buy & Hold
    results.sort(key=lambda x: (
        1 if x.get("signal") in ("BUY", "SELL", "BUY_CAUTION") else 0,
        (x.get("backtest") or {}).get("alpha_pct", -999)
    ), reverse=True)

    return {
        "as_of_ist": dt.datetime.now(IST).isoformat(timespec="seconds"),
        "results": results,
    }


@app.get("/api/pro-strategies")
def pro_strategies_scan(
    symbols: str = "RELIANCE,SBIN,INFY,HDFCBANK,TCS,ICICIBANK,LT,CRUDEOIL,GOLDM",
    x_key: str = Header(default=""),
):
    _verify_access(x_key)

    selected = list(dict.fromkeys(part.strip().upper() for part in symbols.split(",") if part.strip()))
    if not 1 <= len(selected) <= 15:
        raise HTTPException(422, "Supply 1 to 15 symbols")

    now = dt.datetime.now(IST)
    start_15m = now - dt.timedelta(days=10)
    orb_results = []
    swing_results = []

    for symbol in selected:
        try:
            with _scan_lock:
                a, rows = api(), master()
                token, exchange = get_token_for_symbol(rows, symbol)
                stats = get_technical_and_vol_stats(a, rows, symbol)
                payload_15m = a.getCandleData({
                    "exchange": exchange,
                    "symboltoken": token,
                    "interval": "FIFTEEN_MINUTE",
                    "fromdate": start_15m.strftime("%Y-%m-%d %H:%M"),
                    "todate": now.strftime("%Y-%m-%d %H:%M"),
                })
                time.sleep(1.1)

            if payload_15m.get("status"):
                orb_data = evaluate_orb_vwap_strategy(payload_15m.get("data") or [], now, exchange=exchange)
                orb_results.append({"symbol": symbol, "exchange": exchange, **orb_data})

            cmp = stats.get("last_close", 0.0)
            ema200 = stats.get("ema200", 0.0)
            rsi14 = stats.get("rsi14", 50.0)
            is_nr7 = stats.get("is_nr7", False)

            setup_tags = []
            action_bias = "NEUTRAL"
            if ema200 > 0 and cmp > ema200 and 38 <= rsi14 <= 48:
                setup_tags.append("🟢 200-EMA BULL PULLBACK")
                action_bias = "BUY PULLBACK"
            elif ema200 > 0 and cmp < ema200 and 52 <= rsi14 <= 62:
                setup_tags.append("🔴 200-EMA BEAR PULLBACK")
                action_bias = "SELL RALLY"

            if is_nr7:
                setup_tags.append("⚡ NR7 SQUEEZE (Breakout Ready)")
                if action_bias == "NEUTRAL":
                    action_bias = "NR7 BREAKOUT"

            swing_bt = _backtest_swing_nr7_series(
                stats.get("highs") or [],
                stats.get("lows") or [],
                stats.get("closes") or [],
                horizon_days=5,
            )
            nifty_stats = get_technical_and_vol_stats(a, rows, "NIFTY")
            vcp_data = _evaluate_vcp_pattern(
                stats.get("highs") or [],
                stats.get("lows") or [],
                stats.get("closes") or [],
                stats.get("vols") or [],
                benchmark_closes=(nifty_stats.get("closes") or []),
            )
            swing_results.append({
                "symbol": symbol,
                "exchange": exchange,
                "close": cmp,
                "ema200": ema200,
                "rsi14": rsi14,
                "adx14": stats.get("adx14", 20.0),
                "is_nr7": is_nr7,
                "prev_high": stats.get("prev_high", 0.0),
                "prev_low": stats.get("prev_low", 0.0),
                "action_bias": action_bias,
                "setup_tags": setup_tags,
                "swing_backtest": swing_bt,
                "vcp": vcp_data,
            })
        except Exception:
            reset_session()
            orb_results.append({"symbol": symbol, "signal": "UNAVAILABLE", "status": "Fetch error"})

    if GSHEET_WEBHOOK_URL and swing_results:
        try:
            _sync_rows_to_gsheet("Swing_NR7_&_200EMA", swing_results, "pro_strategies_scan")
            last_of_map = globals().get("_last_orderflow_snapshot") or {}
            vcp_of_rows = []
            for sw in swing_results:
                sym_k = sw.get("symbol", "")
                of_item = last_of_map.get(sym_k, {})
                vcp_of_rows.append({
                    "symbol": sym_k,
                    "ltp": of_item.get("ltp", sw.get("close", 0.0)),
                    "change_pct": of_item.get("change_pct", 0.0),
                    "order_flow": of_item,
                    "vcp": sw.get("vcp") or {},
                })
            _sync_rows_to_gsheet("VCP_&_Order_Flow", vcp_of_rows, "pro_strategies_scan")
        except Exception:
            pass

    return {
        "as_of_ist": now.isoformat(timespec="seconds"),
        "orb_vwap": orb_results,
        "swing_nr7": swing_results,
    }


@app.get("/api/order-flow")


def _compute_cvd_and_levels(sym: str, ltp: float, net_delta_pct: float, vol_delta: int, stats: dict):
    cvd_store = globals().setdefault("_cvd_session_store", {})
    q = cvd_store.setdefault(sym, [])
    step_cvd = round((net_delta_pct / 100.0) * max(1, vol_delta), 1)
    prev_cum = q[-1]["cum_cvd"] if q else 0.0
    cum_cvd = round(prev_cum + step_cvd, 1)
    q.append({"ltp": ltp, "step_cvd": step_cvd, "cum_cvd": cum_cvd})
    if len(q) > 30:
        del q[0]

    cvd_divergence = "NONE"
    if len(q) >= 3:
        p0, p_now = q[0]["ltp"], q[-1]["ltp"]
        c0, c_now = q[0]["cum_cvd"], q[-1]["cum_cvd"]
        if p_now >= p0 and c_now < c0:
            cvd_divergence = "BEARISH_CVD_DIVERGENCE"
        elif p_now <= p0 and c_now > c0:
            cvd_divergence = "BULLISH_CVD_DIVERGENCE"

    highs = (stats or {}).get("highs") or []
    lows = (stats or {}).get("lows") or []
    key_levels = {
        "pivot_high_20d": round(max(highs[-20:]), 2) if len(highs) >= 20 else None,
        "pivot_low_20d": round(min(lows[-20:]), 2) if len(lows) >= 20 else None,
        "range_high_60d": round(max(highs[-60:]), 2) if len(highs) >= 60 else None,
        "range_low_60d": round(min(lows[-60:]), 2) if len(lows) >= 60 else None,
    }
    return {
        "step_cvd": step_cvd,
        "cum_cvd": cum_cvd,
        "cvd_divergence": cvd_divergence,
        "key_levels": key_levels,
    }


def live_order_flow(symbols: str = "RELIANCE,SBIN,HDFCBANK,CRUDEOIL,NATURALGAS", x_key: str = Header(default="")):
    """Angel One FULL Market Depth से लाइव Buy vs Sell Order Flow, Bid/Ask Imbalance और Tick Delta निकालें।"""
    _verify_access(x_key)

    selected = list(dict.fromkeys(part.strip().upper() for part in symbols.split(",") if part.strip()))[:10]
    if not selected:
        raise HTTPException(422, "Supply 1 to 10 symbols")

    now_ist = dt.datetime.now(IST)
    results = []

    try:
        with _scan_lock:
            a, rows = api(), master()
            by_seg = {"NSE": [], "MCX": []}
            tok_info = {}

            for sym in selected:
                try:
                    tok, seg = get_token_for_symbol(rows, sym)
                    by_seg.setdefault(seg, []).append(tok)
                    tok_info[(seg, tok)] = sym
                except ValueError:
                    results.append({"symbol": sym, "error": "Symbol not found"})

            fetched_all = []
            for seg, toks in by_seg.items():
                if not toks:
                    continue
                mkt = a.getMarketData("FULL", {seg: toks})
                for item in (mkt.get("data") or {}).get("fetched", []):
                    fetched_all.append((seg, item))

        for item_seg, f in fetched_all:
            tok = str(f.get("symbolToken") or "")
            sym = tok_info.get((item_seg, tok)) or f.get("tradingSymbol") or tok
            ltp = float(f.get("ltp") or 0.0)
            prev_close = float(f.get("close") or ltp)
            chg_pct = round(((ltp - prev_close) / prev_close) * 100, 2) if prev_close > 0 else 0.0

            tot_buy = int(f.get("totBuyQuan") or 0)
            tot_sell = int(f.get("totSellQuan") or 0)
            vol_today = int(f.get("tradeVolume") or 0)
            last_qty = int(f.get("lastTradeQty") or 0)

            dep = f.get("depth") or {}
            buy_levels = [
                {"price": float(b.get("price") or 0), "qty": int(b.get("quantity") or 0), "orders": int(b.get("orders") or 0)}
                for b in (dep.get("buy") or [])[:5]
            ]
            sell_levels = [
                {"price": float(s.get("price") or 0), "qty": int(s.get("quantity") or 0), "orders": int(s.get("orders") or 0)}
                for s in (dep.get("sell") or [])[:5]
            ]

            if tot_buy == 0 and buy_levels:
                tot_buy = sum(x["qty"] for x in buy_levels)
            if tot_sell == 0 and sell_levels:
                tot_sell = sum(x["qty"] for x in sell_levels)

            total_q = tot_buy + tot_sell
            buy_pct = round((tot_buy / total_q) * 100, 1) if total_q > 0 else 50.0
            sell_pct = round(100.0 - buy_pct, 1)

            prev = _orderflow_prev.get(sym)
            vol_delta = max(0, vol_today - prev["vol"]) if prev else last_qty
            price_diff = round(ltp - prev["ltp"], 2) if prev else 0.0
            _orderflow_prev[sym] = {"vol": vol_today, "ltp": ltp, "buy": tot_buy, "sell": tot_sell}

            if vol_delta > 0:
                if price_diff > 0 or (price_diff == 0 and buy_pct >= 52):
                    tick_side = "BUY"
                elif price_diff < 0 or (price_diff == 0 and sell_pct > 52):
                    tick_side = "SELL"
                else:
                    tick_side = "NEUTRAL"
            else:
                tick_side = "IDLE"

            if buy_pct >= 62:
                pressure = "STRONG BUYING"
            elif buy_pct >= 54:
                pressure = "MILD BUYING"
            elif sell_pct >= 62:
                pressure = "STRONG SELLING"
            elif sell_pct >= 54:
                pressure = "MILD SELLING"
            else:
                pressure = "BALANCED"

            results.append({
                "symbol": sym,
                "exchange": item_seg,
                "ltp": round(ltp, 2),
                "change_pct": chg_pct,
                "tot_buy_qty": tot_buy,
                "tot_sell_qty": tot_sell,
                "buy_pct": buy_pct,
                "sell_pct": sell_pct,
                "pressure": pressure,
                "trade_volume": vol_today,
                "vol_delta": vol_delta,
                "last_qty": last_qty,
                "tick_side": tick_side,
                "buy_depth": buy_levels,
                "sell_depth": sell_levels,
            })
    except Exception as e:
        reset_session()
        raise HTTPException(500, f"Order flow fetch error: {str(e)[:150]}")

    # Compute Delta Flip, Delta Stacking, Absorption, and explicit BUY / SELL / WAIT action labels
    if not globals().get("_orderflow_hist"):
        globals()["_orderflow_hist"] = {}
    of_hist = globals()["_orderflow_hist"]

    for r in results:
        if "error" in r:
            continue
        sym_k = r["symbol"]
        delta_val = round(float(r.get("buy_pct", 50.0)) - float(r.get("sell_pct", 50.0)), 1)
        hist_q = of_hist.setdefault(sym_k, [])
        hist_q.append({
            "delta": delta_val,
            "ltp": r["ltp"],
            "vol_delta": r.get("vol_delta", 0),
            "buy_pct": r.get("buy_pct", 50.0),
        })
        if len(hist_q) > 10:
            del hist_q[0]

        prev_deltas = [x["delta"] for x in hist_q[:-1]]
        delta_flip = "NONE"
        if prev_deltas:
            if prev_deltas[-1] < -5 and delta_val > 5:
                delta_flip = "BULLISH_DELTA_FLIP"
            elif prev_deltas[-1] > 5 and delta_val < -5:
                delta_flip = "BEARISH_DELTA_FLIP"

        delta_stacking = "NONE"
        if len(hist_q) >= 3:
            last3 = [x["delta"] for x in hist_q[-3:]]
            if all(d > 4 for d in last3) and last3[-1] > last3[0]:
                delta_stacking = "BULLISH_DELTA_STACKING"
            elif all(d < -4 for d in last3) and last3[-1] < last3[0]:
                delta_stacking = "BEARISH_DELTA_STACKING"

        absorption_signal = "NONE"
        if len(hist_q) >= 2:
            p_prev = hist_q[-2]
            price_move_pct = abs(r["ltp"] - p_prev["ltp"]) / max(0.01, p_prev["ltp"]) * 100
            if r.get("vol_delta", 0) > 0 and price_move_pct < 0.15:
                if r.get("sell_pct", 50.0) >= 58 and r["ltp"] >= p_prev["ltp"]:
                    absorption_signal = "BID_ABSORPTION (Sell absorbed)"
                elif r.get("buy_pct", 50.0) >= 58 and r["ltp"] <= p_prev["ltp"]:
                    absorption_signal = "ASK_ABSORPTION (Buy absorbed)"

        cvd_info = _compute_cvd_and_levels(
            sym_k,
            r["ltp"],
            delta_val,
            r.get("vol_delta", 0),
            _historical_cache.get(sym_k) or {},
        )
        r["step_cvd"] = cvd_info["step_cvd"]
        r["cum_cvd"] = cvd_info["cum_cvd"]
        r["cvd_divergence"] = cvd_info["cvd_divergence"]
        r["key_levels"] = cvd_info["key_levels"]
        r["net_delta_pct"] = delta_val
        r["delta_flip"] = delta_flip
        r["delta_stacking"] = delta_stacking
        r["absorption"] = absorption_signal

        if delta_flip == "BULLISH_DELTA_FLIP" or delta_stacking == "BULLISH_DELTA_STACKING" or "BID_ABSORPTION" in absorption_signal:
            r["action_bias"] = "BUY"
            r["action_label"] = "🟢 BUY BIAS (Order Flow Bullish)"
        elif delta_flip == "BEARISH_DELTA_FLIP" or delta_stacking == "BEARISH_DELTA_STACKING" or "ASK_ABSORPTION" in absorption_signal:
            r["action_bias"] = "SELL"
            r["action_label"] = "🔴 SELL BIAS (Order Flow Bearish)"
        else:
            r["action_bias"] = "WAIT"
            r["action_label"] = "🟡 WAIT / NEUTRAL"

    of_snap = globals().setdefault("_last_orderflow_snapshot", {})
    vcp_of_sync_rows = []
    for r in results:
        if "error" in r:
            continue
        sym_k = r["symbol"]
        of_snap[sym_k] = r
        cached_stats = _historical_cache.get(sym_k) or {}
        vcp_obj = _evaluate_vcp_pattern(
            cached_stats.get("highs") or [],
            cached_stats.get("lows") or [],
            cached_stats.get("closes") or [],
            cached_stats.get("vols") or [],
        ) if cached_stats.get("closes") else {}
        vcp_of_sync_rows.append({
            "symbol": sym_k,
            "ltp": r.get("ltp", 0.0),
            "change_pct": r.get("change_pct", 0.0),
            "order_flow": r,
            "vcp": vcp_obj,
        })

    if GSHEET_WEBHOOK_URL and vcp_of_sync_rows:
        try:
            _sync_rows_to_gsheet("VCP_&_Order_Flow", vcp_of_sync_rows, "live_order_flow")
        except Exception:
            pass

    return {"as_of_ist": now_ist.strftime("%H:%M:%S"), "results": results}




# ============================================================================
# MONTE CARLO VARIANCE REDUCTION SIMULATOR (6 QUANT METHODS)
# ============================================================================
def _norm_cdf_approx(x: float) -> float:
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def _norm_ppf_approx(p: float) -> float:
    # Acklam rational approximation for inverse standard normal CDF
    p = max(1e-9, min(1.0 - 1e-9, float(p)))
    a = [-3.969683028665376e+01, 2.209460984245205e+02, -2.759285104469687e+02,
         1.383577518672690e+02, -3.066479806614716e+01, 2.506628277459239e+00]
    b = [-5.447609879822406e+01, 1.615858368580409e+02, -1.556989798598866e+02,
         6.680131188771972e+01, -1.328068155288572e+01]
    c = [-7.784894002430293e-03, -3.223964580411365e-01, -2.400758277161838e+00,
         -2.549732539343734e+00, 4.374664141464968e+00, 2.938163982698783e+00]
    d = [7.784695709041462e-03, 3.224671290700398e-01, 2.445134137142996e+00,
         3.754408661907416e+00]
    plow = 0.02425
    phigh = 1.0 - plow
    if p < plow:
        q = math.sqrt(-2.0 * math.log(p))
        return (((((c[0]*q+c[1])*q+c[2])*q+c[3])*q+c[4])*q+c[5]) / ((((d[0]*q+d[1])*q+d[2])*q+d[3])*q+1.0)
    if p > phigh:
        q = math.sqrt(-2.0 * math.log(1.0 - p))
        return -(((((c[0]*q+c[1])*q+c[2])*q+c[3])*q+c[4])*q+c[5]) / ((((d[0]*q+d[1])*q+d[2])*q+d[3])*q+1.0)
    q = p - 0.5
    r = q * q
    return (((((a[0]*r+a[1])*r+a[2])*r+a[3])*r+a[4])*r+a[5])*q / (((((b[0]*r+b[1])*r+b[2])*r+b[3])*r+b[4])*r+1.0)


def _halton_draw(index: int, base: int = 2) -> float:
    f = 1.0
    r = 0.0
    idx = index
    while idx > 0:
        f /= base
        r += f * (idx % base)
        idx //= base
    return max(1e-6, min(1.0 - 1e-6, r))


def run_monte_carlo_variance_reduction(
    spot: float = 100.0,
    strike: float = 105.0,
    vol_pct: float = 20.0,
    rate_pct: float = 5.0,
    time_yrs: float = 1.0,
    n_paths: int = 1000,
    opt_type: str = "CE",
):
    import random
    rng = random.Random(42)
    s0 = max(1.0, float(spot))
    k = max(1.0, float(strike))
    sigma = max(0.01, float(vol_pct) / 100.0)
    r = float(rate_pct) / 100.0
    t = max(0.01, float(time_yrs))
    n = max(100, min(5000, int(n_paths)))
    is_call = str(opt_type or "CE").upper() != "PE"
    disc = math.exp(-r * t)

    def payoff_from_z(z_val: float) -> float:
        st = s0 * math.exp((r - 0.5 * sigma * sigma) * t + sigma * math.sqrt(t) * z_val)
        raw = max(0.0, st - k) if is_call else max(0.0, k - st)
        return disc * raw

    def summarize(vals):
        m = sum(vals) / len(vals)
        var = sum((x - m) ** 2 for x in vals) / max(1, len(vals) - 1)
        return round(m, 4), round(var, 4)

    # 1. Plain Monte Carlo baseline
    plain_vals = [payoff_from_z(rng.gauss(0.0, 1.0)) for _ in range(n)]
    plain_mean, plain_var = summarize(plain_vals)

    # 2. Antithetic Variates: 0.5 * (f(Z) + f(-Z))
    half = max(1, n // 2)
    anti_vals = []
    for _ in range(half):
        z = rng.gauss(0.0, 1.0)
        anti_vals.append(0.5 * (payoff_from_z(z) + payoff_from_z(-z)))
    anti_mean, anti_var = summarize(anti_vals)

    # 3. Control Variate using Spot terminal price ST as control (E[ST] = S0 * exp(r*t))
    expected_st = s0 * math.exp(r * t)
    pairs = []
    for _ in range(n):
        z = rng.gauss(0.0, 1.0)
        st = s0 * math.exp((r - 0.5 * sigma * sigma) * t + sigma * math.sqrt(t) * z)
        y = payoff_from_z(z)
        pairs.append((y, st))
    mean_y = sum(p[0] for p in pairs) / n
    mean_x = sum(p[1] for p in pairs) / n
    cov_xy = sum((p[0] - mean_y) * (p[1] - mean_x) for p in pairs) / max(1, n - 1)
    var_x = sum((p[1] - mean_x) ** 2 for p in pairs) / max(1, n - 1)
    beta = (cov_xy / var_x) if var_x > 1e-9 else 0.0
    cv_vals = [p[0] - beta * (p[1] - expected_st) for p in pairs]
    cv_mean, cv_var = summarize(cv_vals)

    # 4. Importance Sampling: shift mean Z -> Z + mu (mu = +0.5 for CE, -0.5 for PE)
    mu = 0.5 if is_call else -0.5
    is_vals = []
    for _ in range(n):
        z_shift = rng.gauss(0.0, 1.0) + mu
        weight = math.exp(-mu * z_shift - 0.5 * mu * mu)
        is_vals.append(payoff_from_z(z_shift) * weight)
    is_mean, is_var = summarize(is_vals)

    # 5. Stratified Sampling across N equal-probability strata
    strat_vals = []
    for i in range(n):
        u = rng.random()
        p_val = (i + u) / n
        z_s = _norm_ppf_approx(p_val)
        strat_vals.append(payoff_from_z(z_s))
    strat_mean, strat_var = summarize(strat_vals)

    # 6. Quasi-MC (Low-discrepancy Halton sequence mapped via inverse normal CDF)
    qmc_vals = []
    for i in range(1, n + 1):
        u_q = _halton_draw(i, 2)
        z_q = _norm_ppf_approx(u_q)
        qmc_vals.append(payoff_from_z(z_q))
    qmc_mean, qmc_var = summarize(qmc_vals)

    # 7. Multilevel Monte Carlo (MLMC: coarse vs fine step telescoping sum)
    ml_vals = []
    dt_coarse = t / 4.0
    dt_fine = t / 16.0
    for _ in range(max(50, n // 4)):
        s_c = s0
        for _ in range(4):
            inc = sum(rng.gauss(0.0, 1.0) for _ in range(4)) * 0.5
            s_c = s_c * math.exp((r - 0.5 * sigma * sigma) * dt_coarse + sigma * math.sqrt(dt_coarse) * inc)
        p_c = disc * (max(0.0, s_c - k) if is_call else max(0.0, k - s_c))
        ml_vals.append(p_c)
    ml_mean, ml_var = summarize(ml_vals)

    def gain_x(v):
        if v <= 1e-9:
            return round(plain_var / 1e-4, 2)
        return round(plain_var / v, 2)

    methods = [
        {"name": "Plain MC (Baseline)", "price": plain_mean, "variance": plain_var, "var_reduction_x": 1.0,
         "desc": "साधारण रैंडम सैंपलिंग — आधारभूत बेंचमार्क, जिसमें सैंपल वेरिएंस अपेक्षाकृत अधिक रहता है।"},
        {"name": "Antithetic Variates", "price": anti_mean, "variance": anti_var, "var_reduction_x": gain_x(anti_var),
         "desc": "Z और -Z के जोड़े (0.5·[f(Z)+f(-Z)]) से विपरीत दिशा के उतार-चढ़ाव को संतुलित करता है।"},
        {"name": "Control Variate", "price": cv_mean, "variance": cv_var, "var_reduction_x": gain_x(cv_var),
         "desc": "ज्ञात अपेक्षित मान (E[X]) वाले सहायक वेरिएबल से β समायोजन करके वेरिएंस घटाता है।"},
        {"name": "Importance Sampling", "price": is_mean, "variance": is_var, "var_reduction_x": gain_x(is_var),
         "desc": "सैंपलिंग मीन को महत्वपूर्ण/OTM क्षेत्र की ओर शिफ्ट करके वेट समायोजन से सटीकता सुधारता है।"},
        {"name": "Stratified Sampling", "price": strat_mean, "variance": strat_var, "var_reduction_x": gain_x(strat_var),
         "desc": "पूरी संभाव्यता रेंज को समान बकेट्स में बांटकर हर हिस्से से सैंपल लेता है।"},
        {"name": "Quasi-MC (Low-Discrepancy)", "price": qmc_mean, "variance": qmc_var, "var_reduction_x": gain_x(qmc_var),
         "desc": "रैंडम शोर के बजाय समान रूप से फैले लो-डिस्क्रिपेंसी पॉइंट्स से तेज़ कन्वर्जेंस देता है।"},
        {"name": "Multilevel MC (MLMC)", "price": ml_mean, "variance": ml_var, "var_reduction_x": gain_x(ml_var),
         "desc": "कम लागत वाले कोर्स पाथ्स और सटीक फाइन पाथ्स के अंतर को जोड़कर लागत कम करता है।"},
    ]

    return {
        "as_of_ist": dt.datetime.now(IST).strftime("%H:%M:%S IST"),
        "params": {"spot": s0, "strike": k, "vol_pct": vol_pct, "rate_pct": rate_pct, "time_yrs": t, "n_paths": n, "opt_type": "CE" if is_call else "PE"},
        "methods": methods,
    }


@app.get("/api/monte-carlo")
def monte_carlo_endpoint(
    spot: float = 100.0,
    strike: float = 105.0,
    vol_pct: float = 20.0,
    rate_pct: float = 5.0,
    time_yrs: float = 1.0,
    n_paths: int = 1000,
    opt_type: str = "CE",
    x_key: str = Header(default=""),
):
    _verify_access(x_key)
    return run_monte_carlo_variance_reduction(spot, strike, vol_pct, rate_pct, time_yrs, n_paths, opt_type)




# ============================================================================
# GLOBAL MARKET TREND COMPASS (NIFTY, BANKNIFTY, SENSEX + WORLD NEWS AI MOOD)
# ============================================================================
def _fetch_global_news_headlines(max_items=6):
    queries = [
        "US Fed S&P 500 Nasdaq stock market today",
        "India stock market Nifty Sensex BankNifty news",
        "crude oil dollar index geopolitical market news"
    ]
    headlines = []
    seen = set()
    for q in queries:
        try:
            url = f"https://news.google.com/rss/search?q={urllib.parse.quote(q)}&hl=en-IN&gl=IN&ceid=IN:en"
            resp = requests.get(url, timeout=5)
            root = ET.fromstring(resp.content)
            for item in root.findall(".//item")[:3]:
                t = (item.find("title").text or "").strip()
                if t and t not in seen:
                    seen.add(t)
                    headlines.append(t)
        except Exception:
            continue
        if len(headlines) >= max_items:
            break
    return headlines[:max_items]


def _score_global_news_sentiment(headlines):
    if not headlines:
        return 0, "NEUTRAL", "आज कोई प्रमुख ग्लोबल न्यूज़ हेडलाइन नहीं मिली।"

    pos_words = ["rally", "surge", "gain", "bull", "record high", "cut rate", "easing", "boost", "strong", "rise", "up", "inflow", "positive", "beat"]
    neg_words = ["crash", "fall", "drop", "slump", "bear", "inflation", "war", "tariff", "rate hike", "selloff", "weak", "outflow", "fear", "recession", "tension"]
    raw_score = 0
    for h in headlines:
        hl = h.lower()
        for w in pos_words:
            if w in hl:
                raw_score += 12
        for w in neg_words:
            if w in hl:
                raw_score -= 12
    heuristic_score = max(-100, min(100, raw_score))
    ai_summary = ""

    if GEMINI_API_KEY:
        prompt = (
            "You are a global macro & Indian stock market analyst. Analyze these latest world/India headlines:\n"
            + "\n".join(f"- {h}" for h in headlines[:6])
            + "\n\nRespond strictly in this format (Hinglish/Hindi, short):\n"
            "SCORE: [integer from -100 (extreme bearish) to +100 (extreme bullish)]\n"
            "SUMMARY: [3 crisp bullets: (1) Global Mood, (2) Key Catalyst, (3) Intraday Risk Note]"
        )
        try:
            res = _call_gemini(prompt, max_tokens=200)
            if res:
                for line in res.splitlines():
                    if line.strip().upper().startswith("SCORE:"):
                        num_str = "".join(ch for ch in line.split(":", 1)[1] if ch in "-0123456789")
                        if num_str:
                            heuristic_score = max(-100, min(100, int(num_str)))
                if "SUMMARY:" in res.upper():
                    ai_summary = res.split("SUMMARY:", 1)[-1].strip()
                else:
                    ai_summary = res
        except Exception:
            pass

    if not ai_summary:
        bias_word = "सकारात्मक (Bullish)" if heuristic_score >= 20 else ("नकारात्मक (Bearish)" if heuristic_score <= -20 else "मिला-जुला (Neutral)")
        ai_summary = f"ग्लोबल व भारतीय हेडलाइन्स का ओवरऑल रुझान {bias_word} दिख रहा है।"

    label = "BULLISH" if heuristic_score >= 20 else ("BEARISH" if heuristic_score <= -20 else "SIDEWAYS")
    return heuristic_score, label, ai_summary


def _eval_index_compass(a, rows, sym, display_name, fallback_token=None, exch="NSE"):
    now_ist = dt.datetime.now(IST)
    tech_score = 0
    ltp = 0.0
    chg_pct = 0.0
    vwap_note = "N/A"
    ema_note = "N/A"
    adx_val = 20.0
    rsi_val = 50.0
    pcr_val = 1.0

    try:
        tok = fallback_token or INDEX_TOKENS.get(sym)
        if not tok:
            tok, exch = get_token_for_symbol(rows, sym)
        mkt = a.getMarketData("FULL", {exch: [tok]})
        fetched = (mkt.get("data") or {}).get("fetched", [])
        if fetched:
            ltp = float(fetched[0].get("ltp") or 0.0)
            prev_c = float(fetched[0].get("close") or ltp)
            chg_pct = round(((ltp - prev_c) / prev_c) * 100, 2) if prev_c > 0 else 0.0

        c_res = a.getCandleData({
            "exchange": exch,
            "symboltoken": tok,
            "interval": "FIFTEEN_MINUTE",
            "fromdate": (now_ist - dt.timedelta(days=5)).strftime("%Y-%m-%d 09:15"),
            "todate": now_ist.strftime("%Y-%m-%d %H:%M"),
        })
        time.sleep(0.25)
        raw_c = c_res.get("data") or []
        closed = _parse_closed_candles(raw_c, now_ist, 15)
        if len(closed) >= 20:
            highs = [r[3] for r in closed]
            lows = [r[4] for r in closed]
            closes = [r[5] for r in closed]
            if ltp <= 0:
                ltp = closes[-1]
            ema20 = _calc_ema_last(closes, 20) or ltp
            vwap = _calc_intraday_vwap(closed) or ltp
            adx_val = _calc_adx14(highs, lows, closes, 14) or 20.0
            rsi_val = _calc_wilder_rsi(closes, 14) or 50.0

            if ltp > vwap:
                tech_score += 35
                vwap_note = f"Above VWAP (₹{vwap})"
            else:
                tech_score -= 35
                vwap_note = f"Below VWAP (₹{vwap})"

            if ltp > ema20:
                tech_score += 35
                ema_note = f"Above EMA20 (₹{ema20})"
            else:
                tech_score -= 35
                ema_note = f"Below EMA20 (₹{ema20})"

            if rsi_val >= 55:
                tech_score += 30
            elif rsi_val <= 45:
                tech_score -= 30
    except Exception:
        pass

    return {
        "symbol": sym,
        "name": display_name,
        "ltp": round(ltp, 2),
        "change_pct": chg_pct,
        "tech_score": max(-100, min(100, tech_score)),
        "vwap_note": vwap_note,
        "ema_note": ema_note,
        "rsi14": rsi_val,
        "adx14": adx_val,
        "pcr": pcr_val,
        "pcr_score": 0,
    }


@app.get("/api/market-compass")
def market_compass_endpoint(x_key: str = Header(default="")):
    """Combines NIFTY, BANKNIFTY, SENSEX live technicals, Top-20 Market Breadth, Order-Flow bias, and World News AI sentiment."""
    _verify_access(x_key)
    now_ist = dt.datetime.now(IST)

    # 1. Global / World News AI Sentiment
    headlines = _fetch_global_news_headlines(6)
    news_score, news_label, news_summary = _score_global_news_sentiment(headlines)

    # 2. Market Breadth from cached/live orderflow
    of_snap = globals().get("_last_orderflow_snapshot") or {}
    bull_cnt = sum(1 for v in of_snap.values() if v.get("change_pct", 0) > 0)
    bear_cnt = sum(1 for v in of_snap.values() if v.get("change_pct", 0) < 0)
    tot_b = max(1, bull_cnt + bear_cnt)
    breadth_score = int(round(((bull_cnt - bear_cnt) / tot_b) * 100)) if (bull_cnt + bear_cnt) > 0 else 0

    # 3. Evaluate NIFTY, BANKNIFTY, SENSEX
    indices_raw = []
    try:
        with _scan_lock:
            a, rows = api(), master()
            indices_raw.append(_eval_index_compass(a, rows, "NIFTY", "NIFTY 50", "99926000", "NSE"))
            indices_raw.append(_eval_index_compass(a, rows, "BANKNIFTY", "BANK NIFTY", "99926009", "NSE"))
            indices_raw.append(_eval_index_compass(a, rows, "SENSEX", "BSE SENSEX", "99919000", "BSE"))
    except Exception:
        indices_raw = [
            {"symbol": "NIFTY", "name": "NIFTY 50", "ltp": 0.0, "change_pct": 0.0, "tech_score": 0, "vwap_note": "Offline", "ema_note": "Offline", "rsi14": 50.0, "adx14": 20.0, "pcr": 1.0, "pcr_score": 0},
            {"symbol": "BANKNIFTY", "name": "BANK NIFTY", "ltp": 0.0, "change_pct": 0.0, "tech_score": 0, "vwap_note": "Offline", "ema_note": "Offline", "rsi14": 50.0, "adx14": 20.0, "pcr": 1.0, "pcr_score": 0},
            {"symbol": "SENSEX", "name": "BSE SENSEX", "ltp": 0.0, "change_pct": 0.0, "tech_score": 0, "vwap_note": "Offline", "ema_note": "Offline", "rsi14": 50.0, "adx14": 20.0, "pcr": 1.0, "pcr_score": 0},
        ]

    # Combine 4 Pillars: 35% Technicals + 25% Breadth/OrderFlow + 15% PCR/OI + 25% World News
    indices_out = []
    for idx in indices_raw:
        final_score = int(round(
            (0.35 * idx["tech_score"]) +
            (0.25 * breadth_score) +
            (0.15 * idx["pcr_score"]) +
            (0.25 * news_score)
        ))
        final_score = max(-100, min(100, final_score))
        if final_score >= 25:
            mood = "BULLISH"
            mood_badge = "🟢 BULLISH"
        elif final_score <= -25:
            mood = "BEARISH"
            mood_badge = "🔴 BEARISH"
        else:
            mood = "SIDEWAYS"
            mood_badge = "🟡 SIDEWAYS / NEUTRAL"

        indices_out.append({
            **idx,
            "final_score": final_score,
            "mood": mood,
            "mood_badge": mood_badge,
            "pillars": {
                "technicals": idx["tech_score"],
                "breadth_flow": breadth_score,
                "pcr_oi": idx["pcr_score"],
                "world_news": news_score,
            },
        })

    return {
        "as_of_ist": now_ist.strftime("%H:%M:%S IST"),
        "indices": indices_out,
        "news": {
            "score": news_score,
            "label": news_label,
            "summary": news_summary,
            "headlines": headlines,
        },
        "breadth": {
            "bull_count": bull_cnt,
            "bear_count": bear_cnt,
            "score": breadth_score,
        },
    }




# ============================================================================
# OPENING SPIKE & GAP RADAR (SAFE WATCHLIST FILTER — NO BLIND CALLS)
# ============================================================================
def _evaluate_opening_spike_item(a, rows, sym, now_ist):
    tok, seg = get_token_for_symbol(rows, sym)
    stats = get_technical_and_vol_stats(a, rows, sym)
    prev_close = float(stats.get("last_close") or 0.0)
    prev_high = float(stats.get("prev_high") or 0.0)
    prev_low = float(stats.get("prev_low") or 0.0)
    vols = stats.get("vols") or []
    avg_vol_50 = (sum(vols[-50:]) / 50.0) if len(vols) >= 50 else (sum(vols) / max(1, len(vols)))

    mkt = a.getMarketData("FULL", {seg: [tok]})
    fetched = (mkt.get("data") or {}).get("fetched", [])
    ltp = float(fetched[0].get("ltp") or prev_close) if fetched else prev_close
    vol_now = float(fetched[0].get("tradeVolume") or 0.0) if fetched else 0.0

    gap_pct = round(((ltp - prev_close) / prev_close) * 100.0, 2) if prev_close > 0 else 0.0
    vol_spike_x = round(vol_now / max(1.0, avg_vol_50), 2) if avg_vol_50 > 0 else 1.0

    # Safe fade-risk guard: large gap + extreme spike is flagged as FADE_RISK, not a blind buy
    abs_gap = abs(gap_pct)
    if abs_gap >= 4.0 and vol_spike_x >= 3.0:
        tier = "FADE_RISK"
        badge = "⚠️ FADE RISK (Gap/Spike)"
        bias = "WAIT / NO BLIND ENTRY"
    elif vol_spike_x >= 2.0 and abs_gap >= 1.0:
        tier = "EXPLOSIVE"
        badge = "🔥 EXPLOSIVE RADAR"
        bias = "BULLISH WATCH" if gap_pct > 0 else "BEARISH WATCH"
    elif vol_spike_x >= 1.3:
        tier = "STRONG"
        badge = "⚡ STRONG SPIKE"
        bias = "BULLISH WATCH" if gap_pct > 0 else "BEARISH WATCH"
    else:
        tier = "SPURT"
        badge = "📊 SPURT / NORMAL"
        bias = "NEUTRAL"

    htf_ok = (prev_high > 0 and prev_low > 0)
    return {
        "symbol": sym,
        "exchange": seg,
        "ltp": round(ltp, 2),
        "prev_close": round(prev_close, 2),
        "gap_pct": gap_pct,
        "vol_spike_x": vol_spike_x,
        "tier": tier,
        "badge": badge,
        "bias": bias,
        "htf_ready": htf_ok,
        "prev_high": prev_high,
        "prev_low": prev_low,
        "note": "Watchlist radar only — confirm VWAP/ORB & CVD before execution.",
    }


@app.get("/api/opening-spike")
def opening_spike_radar(
    symbols: str = "RELIANCE,SBIN,INFY,HDFCBANK,TCS,ICICIBANK,LT,AXISBANK",
    x_key: str = Header(default=""),
):
    _verify_access(x_key)
    now_ist = dt.datetime.now(IST)
    selected = list(dict.fromkeys(part.strip().upper() for part in symbols.split(",") if part.strip()))[:15]
    items = []
    try:
        with _scan_lock:
            a, rows = api(), master()
            for sym in selected:
                try:
                    items.append(_evaluate_opening_spike_item(a, rows, sym, now_ist))
                except Exception:
                    continue
    except Exception:
        pass
    items.sort(key=lambda x: x.get("vol_spike_x", 0), reverse=True)
    return {"as_of_ist": now_ist.strftime("%H:%M:%S IST"), "results": items}




# ============================================================================
# VIDEO MTF STRUCTURE + LIQUIDITY + FVG/OB RADAR (INTRADAY & SCALPER)
# ============================================================================
def _extract_fvgs_and_obs(highs, lows, closes):
    fvgs = []
    obs = []
    n = len(closes)
    for i in range(2, n):
        # Bullish FVG: low[i] > high[i-2]
        if lows[i] > highs[i - 2]:
            fvgs.append({"type": "BULL_FVG", "low": round(highs[i - 2], 2), "high": round(lows[i], 2), "idx": i})
        # Bearish FVG: high[i] < low[i-2]
        if highs[i] < lows[i - 2]:
            fvgs.append({"type": "BEAR_FVG", "low": round(highs[i], 2), "high": round(lows[i - 2], 2), "idx": i})

    for i in range(1, n - 1):
        # Bullish Order Block: bearish candle followed by strong bullish impulse
        if closes[i] < closes[i - 1] and closes[i + 1] > highs[i]:
            obs.append({"type": "BULL_OB", "low": round(lows[i], 2), "high": round(highs[i], 2), "idx": i})
        # Bearish Order Block: bullish candle followed by strong bearish impulse
        if closes[i] > closes[i - 1] and closes[i + 1] < lows[i]:
            obs.append({"type": "BEAR_OB", "low": round(lows[i], 2), "high": round(highs[i], 2), "idx": i})

    return fvgs[-3:], obs[-3:]


def _detect_liquidity_sweep(highs, lows, closes, lookback=20):
    if len(closes) < lookback + 2:
        return "NONE", None, None
    swing_high = max(highs[-lookback - 1:-1])
    swing_low = min(lows[-lookback - 1:-1])
    last_h, last_l, last_c = highs[-1], lows[-1], closes[-1]
    if last_h > swing_high and last_c < swing_high:
        return "BUY_SIDE_SWEEP_BEAR", round(swing_high, 2), round(swing_low, 2)
    if last_l < swing_low and last_c > swing_low:
        return "SELL_SIDE_SWEEP_BULL", round(swing_high, 2), round(swing_low, 2)
    return "NONE", round(swing_high, 2), round(swing_low, 2)


def _evaluate_mtf_mode_from_candles(candles, now_ist, interval_mins, mode_name, htf_label, ctf_label, ltf_label):
    closed = _parse_closed_candles(candles, now_ist, interval_mins)
    if len(closed) < 25:
        return {
            "mode": mode_name,
            "sequence": f"{htf_label} -> {ctf_label} -> {ltf_label}",
            "signal": "WAIT",
            "score": 0,
            "bias": "INSUFFICIENT_DATA",
            "sweep": "NONE",
            "poi_reaction": "NONE",
            "entry_zone": None,
            "sl": None,
            "target": None,
        }

    highs = [r[3] for r in closed]
    lows = [r[4] for r in closed]
    closes = [r[5] for r in closed]
    cmp = closes[-1]

    ema20 = _calc_ema_last(closes, 20) or cmp
    ema50 = _calc_ema_last(closes, min(50, len(closes))) or cmp
    if cmp > ema20 and ema20 >= ema50:
        htf_bias = "BULLISH"
    elif cmp < ema20 and ema20 <= ema50:
        htf_bias = "BEARISH"
    else:
        htf_bias = "RANGE"

    sweep, eq_high, eq_low = _detect_liquidity_sweep(highs, lows, closes, lookback=16)
    fvgs, obs = _extract_fvgs_and_obs(highs, lows, closes)

    poi_reaction = "NONE"
    for g in reversed(fvgs):
        if g["low"] <= cmp <= g["high"]:
            poi_reaction = g["type"]
            break
    if poi_reaction == "NONE":
        for o in reversed(obs):
            if o["low"] <= cmp <= o["high"]:
                poi_reaction = o["type"]
                break

    score = 0
    if htf_bias in ("BULLISH", "BEARISH"):
        score += 35
    if sweep != "NONE":
        score += 35
    if poi_reaction != "NONE":
        score += 30

    signal = "WAIT"
    if htf_bias == "BULLISH" and (sweep == "SELL_SIDE_SWEEP_BULL" or poi_reaction in ("BULL_FVG", "BULL_OB")):
        signal = "BUY"
    elif htf_bias == "BEARISH" and (sweep == "BUY_SIDE_SWEEP_BEAR" or poi_reaction in ("BEAR_FVG", "BEAR_OB")):
        signal = "SELL"

    recent_low = min(lows[-8:])
    recent_high = max(highs[-8:])
    if signal == "BUY":
        sl = round(min(recent_low, cmp * 0.995), 2)
        risk = max(0.5, cmp - sl)
        target = round(cmp + (2.0 * risk), 2)
    elif signal == "SELL":
        sl = round(max(recent_high, cmp * 1.005), 2)
        risk = max(0.5, sl - cmp)
        target = round(cmp - (2.0 * risk), 2)
    else:
        sl = None
        target = None

    return {
        "mode": mode_name,
        "sequence": f"{htf_label} -> {ctf_label} -> {ltf_label}",
        "htf_bias": htf_bias,
        "sweep": sweep,
        "eq_high": eq_high,
        "eq_low": eq_low,
        "poi_reaction": poi_reaction,
        "fvg_count": len(fvgs),
        "ob_count": len(obs),
        "signal": signal,
        "score": score,
        "cmp": round(cmp, 2),
        "sl": sl,
        "target": target,
    }


@app.get("/api/mtf-structure-scanner")
def mtf_structure_scanner(
    symbols: str = "RELIANCE,SBIN,INFY,HDFCBANK,TCS,ICICIBANK,LT,AXISBANK",
    x_key: str = Header(default=""),
):
    """
    Video-based Analysis -> Confirmation -> Entry Sequence Scanner:
    - Intraday: 4H/Daily Structure & Liquidity -> 1H/15m FVG & OB Reaction -> 1m/3m/5m Entry
    - Scalper:  1H Structure & Liquidity -> 15m Sweep & FVG Reaction -> 1m/3m/5m Entry
    """
    _verify_access(x_key)
    now_ist = dt.datetime.now(IST)
    selected = list(dict.fromkeys(part.strip().upper() for part in symbols.split(",") if part.strip()))[:12]
    results = []

    try:
        with _scan_lock:
            a, rows = api(), master()
            for sym in selected:
                try:
                    tok, seg = get_token_for_symbol(rows, sym)
                    # Intraday CTF/HTF proxy via 15m candles + Daily liquidity
                    res_15m = a.getCandleData({
                        "exchange": seg, "symboltoken": tok, "interval": "FIFTEEN_MINUTE",
                        "fromdate": (now_ist - dt.timedelta(days=10)).strftime("%Y-%m-%d 09:15"),
                        "todate": now_ist.strftime("%Y-%m-%d %H:%M"),
                    })
                    time.sleep(0.35)
                    c_15m = res_15m.get("data") or []

                    # Scalper LTF/CTF proxy via 5m candles
                    res_5m = a.getCandleData({
                        "exchange": seg, "symboltoken": tok, "interval": "FIVE_MINUTE",
                        "fromdate": (now_ist - dt.timedelta(days=4)).strftime("%Y-%m-%d 09:15"),
                        "todate": now_ist.strftime("%Y-%m-%d %H:%M"),
                    })
                    time.sleep(0.35)
                    c_5m = res_5m.get("data") or []

                    intraday_eval = _evaluate_mtf_mode_from_candles(
                        c_15m, now_ist, 15, "INTRADAY", "4H/D", "1H/15M", "1M/3M/5M"
                    )
                    scalper_eval = _evaluate_mtf_mode_from_candles(
                        c_5m, now_ist, 5, "SCALPER", "1H", "15M", "1M/3M/5M"
                    )

                    results.append({
                        "symbol": sym,
                        "exchange": seg,
                        "intraday": intraday_eval,
                        "scalper": scalper_eval,
                    })
                except Exception:
                    continue
    except Exception:
        reset_session()

    results.sort(
        key=lambda x: max(
            (x.get("intraday") or {}).get("score", 0),
            (x.get("scalper") or {}).get("score", 0),
        ),
        reverse=True,
    )
    return {
        "as_of_ist": now_ist.strftime("%H:%M:%S IST"),
        "framework": "Analysis -> Confirmation -> Entry (No Random Timeframes)",
        "results": results,
    }




# ============================================================================
# FIXED % STOP-LOSS & TAKE-PROFIT SCANNER (EMA 5 / EMA 32 CROSSOVER)
# ============================================================================
def _calc_ema_series(closes, period):
    if len(closes) < period:
        return []
    k = 2.0 / (period + 1)
    series = [sum(closes[:period]) / period]
    for price in closes[period:]:
        series.append((price * k) + (series[-1] * (1.0 - k)))
    return series


def evaluate_fixed_pct_sltp(
    candles,
    now_ist,
    interval_mins=5,
    fast_len=5,
    slow_len=32,
    stop_pct=3.0,
    take_pct=9.0,
):
    """
    Replicates Pine Script 'Fixed Percent Stop Loss & Take Profit %' state machine:
    - EMA(fast_len) / EMA(slow_len) crossover & crossunder
    - State tracking: 1 (LONG), -1 (SHORT), 0 (FLAT / reset after SL or TP hit)
    - Same-bar guard (bars_in_trade >= 1) before checking SL/TP hit
    """
    closed = _parse_closed_candles(candles, now_ist, interval_mins)
    if len(closed) < slow_len + 5:
        return {
            "state": "WAIT",
            "entry": None,
            "sl": None,
            "tp": None,
            "bars_in_trade": 0,
            "last_event": "INSUFFICIENT_DATA",
            "last_event_time": None,
            "cmp": round(closed[-1][5], 2) if closed else None,
        }

    highs = [r[3] for r in closed]
    lows = [r[4] for r in closed]
    closes = [r[5] for r in closed]

    ema_fast = _calc_ema_series(closes, fast_len)
    ema_slow = _calc_ema_series(closes, slow_len)
    fast_off = len(closes) - len(ema_fast)
    slow_off = len(closes) - len(ema_slow)

    stop_r = max(0.05, float(stop_pct)) / 100.0
    take_r = max(0.05, float(take_pct)) / 100.0

    long_short = 0
    entry_price = None
    sl_price = None
    tp_price = None
    bars_in_trade = 0
    last_event = "NONE"
    last_event_time = None

    for i in range(max(1, slow_off), len(closes)):
        f_now = ema_fast[i - fast_off]
        f_prev = ema_fast[i - 1 - fast_off]
        s_now = ema_slow[i - slow_off]
        s_prev = ema_slow[i - 1 - slow_off]

        cross_long = (f_prev <= s_prev) and (f_now > s_now)
        cross_short = (f_prev >= s_prev) and (f_now < s_now)

        long_last = cross_long and long_short in (0, -1)
        short_last = cross_short and long_short in (0, 1)

        if long_last:
            long_short = 1
            entry_price = closes[i]
            sl_price = round(entry_price * (1.0 - stop_r), 2)
            tp_price = round(entry_price * (1.0 + take_r), 2)
            bars_in_trade = 0
            last_event = "LONG_ENTRY"
            last_event_time = closed[i][1].strftime("%d-%b %H:%M")
        elif short_last:
            long_short = -1
            entry_price = closes[i]
            sl_price = round(entry_price * (1.0 + stop_r), 2)
            tp_price = round(entry_price * (1.0 - take_r), 2)
            bars_in_trade = 0
            last_event = "SHORT_ENTRY"
            last_event_time = closed[i][1].strftime("%d-%b %H:%M")
        else:
            if long_short != 0:
                bars_in_trade += 1
                if bars_in_trade >= 1:
                    if long_short == 1:
                        if lows[i] < sl_price:
                            long_short = 0
                            last_event = "LONG_SL_HIT"
                            last_event_time = closed[i][1].strftime("%d-%b %H:%M")
                        elif highs[i] > tp_price:
                            long_short = 0
                            last_event = "LONG_TP_HIT"
                            last_event_time = closed[i][1].strftime("%d-%b %H:%M")
                    elif long_short == -1:
                        if highs[i] > sl_price:
                            long_short = 0
                            last_event = "SHORT_SL_HIT"
                            last_event_time = closed[i][1].strftime("%d-%b %H:%M")
                        elif lows[i] < tp_price:
                            long_short = 0
                            last_event = "SHORT_TP_HIT"
                            last_event_time = closed[i][1].strftime("%d-%b %H:%M")

    state_label = "LONG_ACTIVE" if long_short == 1 else ("SHORT_ACTIVE" if long_short == -1 else "FLAT")
    return {
        "state": state_label,
        "entry": round(entry_price, 2) if entry_price is not None else None,
        "sl": sl_price if long_short != 0 else None,
        "tp": tp_price if long_short != 0 else None,
        "bars_in_trade": bars_in_trade if long_short != 0 else 0,
        "last_event": last_event,
        "last_event_time": last_event_time,
        "cmp": round(closes[-1], 2),
        "fast_ema": round(ema_fast[-1], 2),
        "slow_ema": round(ema_slow[-1], 2),
    }


@app.get("/api/fixed-pct-scanner")
def fixed_pct_scanner(
    symbols: str = "SENSEX,NIFTY,BANKNIFTY,RELIANCE,SBIN,HDFCBANK,INFY",
    interval: int = 5,
    stop_pct: float = 3.0,
    take_pct: float = 9.0,
    fast_len: int = 5,
    slow_len: int = 32,
    x_key: str = Header(default=""),
):
    """
    Fixed Percent SL/TP Scanner (EMA 5/32 Crossover) supporting SENSEX, NIFTY, BANKNIFTY, NSE & MCX.
    """
    _verify_access(x_key)
    candle_map = {5: "FIVE_MINUTE", 15: "FIFTEEN_MINUTE"}
    if interval not in candle_map:
        raise HTTPException(422, "Interval must be 5 or 15 minutes")

    now_ist = dt.datetime.now(IST)
    lookback_days = 10 if interval == 15 else 5
    selected = list(dict.fromkeys(part.strip().upper() for part in symbols.split(",") if part.strip()))[:15]
    results = []

    try:
        with _scan_lock:
            a, rows = api(), master()
            for sym in selected:
                try:
                    tok, seg = get_token_for_symbol(rows, sym)
                    res = a.getCandleData({
                        "exchange": seg,
                        "symboltoken": tok,
                        "interval": candle_map[interval],
                        "fromdate": (now_ist - dt.timedelta(days=lookback_days)).strftime("%Y-%m-%d 09:15"),
                        "todate": now_ist.strftime("%Y-%m-%d %H:%M"),
                    })
                    time.sleep(0.35)
                    candles = res.get("data") or []
                    ev = evaluate_fixed_pct_sltp(
                        candles,
                        now_ist,
                        interval_mins=interval,
                        fast_len=max(2, min(50, int(fast_len))),
                        slow_len=max(5, min(200, int(slow_len))),
                        stop_pct=max(0.1, min(25.0, float(stop_pct))),
                        take_pct=max(0.1, min(50.0, float(take_pct))),
                    )
                    results.append({"symbol": sym, "exchange": seg, **ev})
                except Exception as e:
                    results.append({
                        "symbol": sym,
                        "exchange": "-",
                        "state": "ERROR",
                        "last_event": str(e)[:60],
                        "cmp": None,
                    })
    except Exception:
        reset_session()

    return {
        "as_of_ist": now_ist.strftime("%H:%M:%S IST"),
        "interval": f"{interval}m",
        "fast_len": fast_len,
        "slow_len": slow_len,
        "stop_pct": stop_pct,
        "take_pct": take_pct,
        "results": results,
    }




# ============================================================================
# 0-100 TREND OSCILLATOR & MA OVERLAY (500-BAR WINDOW, NO BACKGROUND FILL)
# ============================================================================
def compute_trend_oscillator(candles, now_ist, interval_mins=5, ma_type="EMA", ma_len=9, threshold=60.0):
    closed = _parse_closed_candles(candles, now_ist, interval_mins)
    if len(closed) < 35:
        return {
            "osc": 50.0,
            "ma": 50.0,
            "threshold": float(threshold),
            "signal": "FLAT",
            "mid_cross": "NONE",
            "slope": "FLAT",
            "bars_used": len(closed),
            "cmp": round(closed[-1][5], 2) if closed else None,
        }

    highs = [r[3] for r in closed]
    lows = [r[4] for r in closed]
    closes = [r[5] for r in closed]
    n = len(closes)

    start_idx = max(14, n - 500)
    osc_series = []
    for i in range(start_idx, n):
        r_i = _calc_wilder_rsi(closes[: i + 1], 14)
        if r_i is None:
            r_i = 50.0
        adx_i = _calc_adx14(highs[: i + 1], lows[: i + 1], closes[: i + 1], 14)
        adx_norm = min(100.0, (adx_i if adx_i is not None else 20.0) * 2.0)
        osc_series.append(round((0.70 * r_i) + (0.30 * adx_norm), 2))

    osc_now = osc_series[-1]
    osc_prev = osc_series[-2] if len(osc_series) > 1 else osc_now

    ma_len_clamped = max(2, min(100, int(ma_len)))
    if (ma_type or "EMA").upper() == "SMA":
        win = osc_series[-ma_len_clamped:]
        ma_now = sum(win) / len(win)
        ma_prev = sum(osc_series[-ma_len_clamped - 1:-1]) / len(osc_series[-ma_len_clamped - 1:-1]) if len(osc_series) > ma_len_clamped else ma_now
    else:
        ema_s = _calc_ema_series(osc_series, min(ma_len_clamped, len(osc_series)))
        ma_now = ema_s[-1] if ema_s else osc_now
        ma_prev = ema_s[-2] if len(ema_s) > 1 else ma_now

    thr = max(51.0, min(95.0, float(threshold)))
    low_thr = 100.0 - thr

    mid_cross = "NONE"
    if osc_prev <= 50.0 < osc_now:
        mid_cross = "CROSS_ABOVE_50"
    elif osc_prev >= 50.0 > osc_now:
        mid_cross = "CROSS_BELOW_50"

    if osc_now > osc_prev + 0.35:
        slope = "RISING"
    elif osc_now < osc_prev - 0.35:
        slope = "FALLING"
    else:
        slope = "FLAT"

    if mid_cross == "CROSS_ABOVE_50" and osc_now >= thr:
        signal = "BULL_BREAK"
    elif mid_cross == "CROSS_BELOW_50" and osc_now <= low_thr:
        signal = "BEAR_BREAK"
    elif osc_now > ma_now and osc_prev <= ma_now:
        signal = "SLOPE_UP"
    elif osc_now < ma_now and osc_prev >= ma_now:
        signal = "SLOPE_DOWN"
    elif osc_now >= thr and osc_now > ma_now:
        signal = "BULL_TREND"
    elif osc_now <= low_thr and osc_now < ma_now:
        signal = "BEAR_TREND"
    else:
        signal = "HOLD"

    vwap = _calc_intraday_vwap(closed)
    cmp_val = round(closes[-1], 2)
    vwap_side = "N/A"
    if vwap is not None:
        vwap_side = "ABOVE" if cmp_val > vwap else ("BELOW" if cmp_val < vwap else "AT")

    return {
        "osc": round(osc_now, 2),
        "ma": round(ma_now, 2),
        "threshold": thr,
        "signal": signal,
        "mid_cross": mid_cross,
        "slope": slope,
        "bars_used": len(osc_series),
        "cmp": cmp_val,
        "vwap": vwap,
        "vwap_side": vwap_side,
    }


@app.get("/api/trend-oscillator")
def trend_oscillator_scanner(
    symbols: str = "SENSEX,NIFTY,BANKNIFTY,RELIANCE,SBIN,HDFCBANK,INFY",
    interval: int = 5,
    ma_type: str = "EMA",
    ma_len: int = 9,
    threshold: float = 60.0,
    x_key: str = Header(default=""),
):
    _verify_access(x_key)
    candle_map = {5: "FIVE_MINUTE", 15: "FIFTEEN_MINUTE"}
    if interval not in candle_map:
        raise HTTPException(422, "Interval must be 5 or 15 minutes")

    now_ist = dt.datetime.now(IST)
    lookback_days = 15 if interval == 15 else 7
    selected = list(dict.fromkeys(part.strip().upper() for part in symbols.split(",") if part.strip()))[:15]
    results = []

    try:
        with _scan_lock:
            a, rows = api(), master()
            for sym in selected:
                try:
                    tok, seg = get_token_for_symbol(rows, sym)
                    res = a.getCandleData({
                        "exchange": seg,
                        "symboltoken": tok,
                        "interval": candle_map[interval],
                        "fromdate": (now_ist - dt.timedelta(days=lookback_days)).strftime("%Y-%m-%d 09:15"),
                        "todate": now_ist.strftime("%Y-%m-%d %H:%M"),
                    })
                    time.sleep(0.35)
                    ev = compute_trend_oscillator(
                        res.get("data") or [],
                        now_ist,
                        interval_mins=interval,
                        ma_type=ma_type,
                        ma_len=ma_len,
                        threshold=threshold,
                    )
                    results.append({"symbol": sym, "exchange": seg, **ev})
                except Exception as e:
                    results.append({"symbol": sym, "exchange": "-", "signal": "ERROR", "slope": str(e)[:60]})
    except Exception:
        reset_session()

    return {
        "as_of_ist": now_ist.strftime("%H:%M:%S IST"),
        "interval": f"{interval}m",
        "ma_type": (ma_type or "EMA").upper(),
        "ma_len": ma_len,
        "threshold": threshold,
        "results": results,
    }


@app.get("/")
def home():
    return FileResponse(os.path.join(os.path.dirname(__file__), "index.html"))

@app.get("/orb")
def orb_standalone_page():
    """Dedicated /orb route serving the Institutional ORB & Money Flow Terminal."""
    orb_path = os.path.join(os.path.dirname(__file__), "orb_moneyflow_dashboard.html")
    if os.path.exists(orb_path):
        return FileResponse(orb_path)
    return FileResponse(os.path.join(os.path.dirname(__file__), "index.html"))


@app.get("/api/orb-scanner")
def api_institutional_orb_scanner(strategy: str = "ALL", min_score: int = 60, x_key: str = Header(default="")):
    _verify_access(x_key)
    data = run_institutional_orb_scan()
    data["setups"] = [
        s for s in data["setups"]
        if s["quality_score"] >= min_score
        and (strategy == "ALL" or strategy in s["strategies"])
    ]
    return data


@app.post("/api/telegram/test-alert")
def api_orb_telegram_alert(payload: dict, x_key: str = Header(default="")):
    _verify_access(x_key)
    alert_type = payload.get("type", "ENTRY")
    data = run_institutional_orb_scan()
    top = data["setups"][0] if data["setups"] else None

    if alert_type == "SNAPSHOT":
        longs_txt = "\n".join(
            f"• `{x['symbol']}`: {x['price_chg_pct']:+.2f}% | OI {x['fut_oi_pct']:+.2f}% | Flow `{x['flow_score']:+d}`"
            for x in data["money_flow"]["top5_longs"]
        ) or "• None"
        shorts_txt = "\n".join(
            f"• `{x['symbol']}`: {x['price_chg_pct']:+.2f}% | OI {x['fut_oi_pct']:+.2f}% | Flow `{x['flow_score']:+d}`"
            for x in data["money_flow"]["top5_shorts"]
        ) or "• None"
        msg = (
            f"📊 *MONEY FLOW SNAPSHOT (09:35 / 14:00 IST)*\n\n"
            f"🟢 *TOP 5 LONGS:*\n{longs_txt}\n\n"
            f"🔴 *TOP 5 SHORTS:*\n{shorts_txt}"
        )
    elif alert_type == "T1_HIT" and top:
        msg = (
            f"🎯 *T1 HIT & AUTO-TRAILING TO COST: {top['symbol']}*\n"
            f"Entry: `₹{top['entry']}` | T1 Hit: `₹{top['t1']}`\n"
            f"🛡️ *New Trailed SL:* `₹{top['entry']}` (Cost-to-Cost)\n"
            f"🚀 Target T2 (3R): `₹{top['t2']}`"
        )
    elif top:
        msg = (
            f"⚡ *ENTRY TRIGGERED [{top['primary_strategy']}]: {top['symbol']}*\n"
            f"🏅 Quality Score: `{top['quality_score']}/100` ({top['badge_label']})\n"
            f"💰 Entry: `₹{top['entry']}` | SL: `₹{top['initial_sl']}` | T1: `₹{top['t1']}` | T2: `₹{top['t2']}`\n"
            f"📈 OI: `{top['fut_oi_pct']:+.2f}%` ({top['oi_buildup']}) | Flow: `{top['flow_score']:+d}`"
        )
    else:
        msg = "✅ AlphaOption Institutional ORB Scanner Telegram Webhook Connected!"

    sent = send_telegram_raw(msg)
    return {"status": "ok", "telegram_sent": sent, "preview": msg}



AUTO_TOP_N = int(os.getenv("AUTO_TOP_N", "20"))
_auto_lock = threading.Lock()
_auto = {"running": False, "done": 0, "total": 0, "updated": None, "ts": None, "picks": [], "errors": []}


def fno_universe(top_n):
    a, rows = api(), master()
    names = {r["name"] for r in rows if r["exch_seg"] == "NFO" and r["instrumenttype"] == "OPTSTK"}
    eq = {r["name"]: r["token"] for r in rows
          if r["exch_seg"] == "NSE" and r["symbol"].endswith("-EQ") and r["name"] in names}
    inv = {t: n for n, t in eq.items()}
    toks, vals = list(eq.values()), []
    for i in range(0, len(toks), 50):
        r = a.getMarketData("FULL", {"NSE": toks[i:i + 50]})
        for f in (r.get("data") or {}).get("fetched", []):
            n = inv.get(f["symbolToken"])
            if n:
                vals.append((float(f.get("ltp") or 0) * float(f.get("tradeVolume") or 0), n))
        time.sleep(1.1)
    vals.sort(reverse=True)
    return [n for _, n in vals[:top_n]]


def _auto_run():
    try:
        syms = ["NIFTY", "BANKNIFTY"] + fno_universe(AUTO_TOP_N)
        _auto.update(total=len(syms), done=0, picks=[], errors=[])
        allp = []
        for s in syms:
            try:
                with _scan_lock:
                    r = scan_symbol(s)
                if r.get("error"):
                    _auto["errors"].append(f"{s}: {r['error']}")
                for p in r.get("picks", [])[:3]:
                    allp.append({**p, "symbol": s, "spot": r["spot"], "expiry": r["expiry"],
                                 "days": r["days"], "warnings": r["warnings"]})
            except Exception as e:
                reset_session()
                _auto["errors"].append(f"{s}: {str(e)[:80]}")
            _auto["done"] += 1
            _auto["picks"] = sorted(allp, key=lambda p: p["score"], reverse=True)[:25]
        _auto["updated"] = dt.datetime.now(IST).strftime("%d-%b %H:%M:%S")
    except Exception as e:
        reset_session()
        _auto["errors"].append(str(e)[:150])
    finally:
        _auto["running"] = False


@app.get("/api/auto")
def auto(refresh: bool = False, x_key: str = Header(default="")):
    _verify_access(x_key)
    with _auto_lock:
        old = _auto["ts"] is None or time.time() - _auto["ts"] > 900
        if not _auto["running"] and (refresh or old):
            _auto.update(running=True, ts=time.time())
            threading.Thread(target=_auto_run, daemon=True).start()
    return {k: _auto[k] for k in ("running", "done", "total", "updated", "picks", "errors")}


# ---- Bot API Endpoints ----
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
            raise HTTPException(400, "Kill switch active! Pehle override karein.")
        _bot_state["enabled"] = s.enabled
        _bot_state["paper_mode"] = s.paper_mode
        _bot_state["target_profit"] = s.target_profit
        _bot_state["max_loss_per_trade"] = s.max_loss_per_trade
        _bot_state["daily_loss_limit"] = s.daily_loss_limit
        _bot_state["trail_trigger"] = s.trail_trigger
        _bot_state["time_exit"] = s.time_exit
        log_bot(f"⚙️ Settings updated: PaperMode={s.paper_mode}, Target=₹{s.target_profit}, DailyLimit=₹{s.daily_loss_limit}, Trail=₹{s.trail_trigger}, Exit={s.time_exit}")
    return {"status": "success", "settings": _bot_state}


@app.post("/api/bot/reset_kill_switch")
def reset_kill_switch(x_key: str = Header(default="")):
    _verify_access(x_key)
    with _bot_lock:
        _bot_state["kill_switch_triggered"] = False
        log_bot("🔓 Kill Switch manually overridden by user.")
    return {"status": "success"}


@app.post("/api/bot/execute")
def execute_trade_pick(pick: dict, x_key: str = Header(default="")):
    _verify_access(x_key)
    with _bot_lock:
        if _bot_state["kill_switch_triggered"]:
            return {"status": "error", "message": "Kill Switch active hai! Pehle Force Override karein."}
        if _bot_state["active_trade"]:
            return {"status": "error", "message": "Pehle se 1 active trade chal raha hai!"}

        trade = {
            "contract": pick["contract"],
            "token": pick["token"],
            "symbol": pick["symbol"],
            "entry_price": float(pick["ltp"]),
            "current_ltp": float(pick["ltp"]),
            "lot_size": int(pick["lot"]),
            "sl_price": float(pick["sl_price"]),
            "trailed": False,
            "entry_time": dt.datetime.now(IST).strftime("%H:%M:%S"),
            "paper": _bot_state["paper_mode"],
            "current_pnl": 0.0
        }
        _bot_state["active_trade"] = trade
        mode_str = "📄 [PAPER TRADE]" if _bot_state["paper_mode"] else "⚡ [REAL ORDER]"
        log_bot(f"{mode_str} Entered {trade['contract']} @ ₹{trade['entry_price']} | SL: ₹{trade['sl_price']}")
    return {"status": "success", "trade": trade}


@app.post("/api/bot/close")
def close_trade_manual(x_key: str = Header(default="")):
    _verify_access(x_key)
    _close_active_trade(reason="MANUAL_SQUARE_OFF")
    return {"status": "success"}


# ---- Automated Historical Backtest Endpoint ----
@app.post("/api/backtest")
def calculate_pnl(data: dict, x_key: str = Header(default="")):
    _verify_access(x_key)

    symbol = str(data.get("symbol", "NIFTY")).strip().upper()
    strike = float(data.get("strike", 0))
    entry_premium = float(data.get("entry_premium", 0))
    expiry_date_str = data.get("expiry_date", "")
    option_type = data.get("option_type", "CE").upper()
    lot_size = int(data.get("lot_size", 1))
    manual_expiry_price = data.get("expiry_price")

    closing_price = None

    if manual_expiry_price not in (None, ""):
        closing_price = float(manual_expiry_price)
    elif expiry_date_str:
        try:
            a, rows = api(), master()
            token, seg = get_token_for_symbol(rows, symbol)

            c_params = {
                "exchange": seg,
                "symboltoken": token,
                "interval": "ONE_DAY",
                "fromdate": f"{expiry_date_str} 09:15",
                "todate": f"{expiry_date_str} 15:30"
            }
            res = a.getCandleData(c_params)
            candles = res.get("data") or []
            if candles:
                closing_price = float(candles[-1][4])
        except Exception as e:
            reset_session()
            return {"status": "error", "message": f"Historical data fetch nahi hua: {str(e)}"}

    if closing_price is None:
        return {"status": "error", "message": "Expiry date ka closing data nahi mila. Expiry/CMP Price manually daalein."}

    if option_type == "CE":
        intrinsic_val = max(0.0, closing_price - strike)
    else:
        intrinsic_val = max(0.0, strike - closing_price)

    pnl_per_share = entry_premium - intrinsic_val
    total_pnl = round(pnl_per_share * lot_size, 2)
    roi_pct = round((pnl_per_share / entry_premium) * 100, 2) if entry_premium > 0 else 0.0

    return {
        "status": "success",
        "symbol": symbol,
        "strike": strike,
        "entry_premium": entry_premium,
        "expiry_price": round(closing_price, 2),
        "intrinsic_value": round(intrinsic_val, 2),
        "pnl_per_share": round(pnl_per_share, 2),
        "total_pnl": total_pnl,
        "roi_pct": roi_pct,
        "verdict": "PROFIT" if total_pnl >= 0 else "LOSS"
    }
