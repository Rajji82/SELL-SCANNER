"""Option-selling & Intraday scanner (Angel One SmartAPI) supporting NSE Equities, NFO Options, MCX Commodities (FUTCOM), and Custom 15m RSI+EMA25 Strategy with TradingAgents-style Bull vs Bear + Risk Manager AI Verdict, Telegram Alerts, NIFTY Top 20 Tracker, 9:00 AM Morning Brief & 9:00 AM - 11:30 PM Auto-Scanner."""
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

# यदि Risk Manager किसी सिग्नल को AVOID/TRAP कहे, तो Telegram अलर्ट रोकें (Default: true)
SKIP_AVOID_ALERTS = os.getenv("SKIP_AVOID_ALERTS", "true").lower() in ("1", "true", "yes")

# Background Intraday Auto-Scanner Watchlist (NSE + MCX Commodities)
AUTO_SIGNAL_WATCHLIST = [
    s.strip().upper()
    for s in os.getenv(
        "AUTO_SIGNAL_WATCHLIST",
        "RELIANCE,SBIN,INFY,HDFCBANK,TCS,CRUDEOIL,NATURALGAS,GOLDM,SILVERM"
    ).split(",")
    if s.strip()
]
AUTO_SIGNAL_INTERVAL = int(os.getenv("AUTO_SIGNAL_INTERVAL", "5"))

# कस्टम 15-मिनट स्ट्रैटेजी बैकग्राउंड ऑटो-स्कैनर सेटिंग्स
ENABLE_CUSTOM_15M_AUTO = os.getenv("ENABLE_CUSTOM_15M_AUTO", "true").lower() in ("1", "true", "yes")
CUSTOM_15M_TOLERANCE = float(os.getenv("CUSTOM_15M_TOLERANCE", "0.0"))
CUSTOM_15M_FIRST_ONLY = os.getenv("CUSTOM_15M_FIRST_ONLY", "false").lower() in ("1", "true", "yes")

DELTA_MIN, DELTA_MAX = 0.10, 0.25
MAX_SPREAD_PCT = 5.0
MIN_OI, MIN_VOL = 1000, 100
SL_MULTIPLE = 2.0
EVENTS = {}

MASTER_URL = "https://margincalculator.angelbroking.com/OpenAPI_File/files/OpenAPIScripMaster.json"
INDEX_TOKENS = {"NIFTY": "99926000", "BANKNIFTY": "99926009"}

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

# Bot State with Paper Trading, Trailing SL, Time Exit & Kill Switch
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
    """Gemini API को कॉल करके साफ़ टेक्स्ट रिस्पॉन्स निकालें।"""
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
    """TradingAgents स्टाइल Multi-Agent Analysis: Bull Case vs Bear Case + Risk Manager Verdict."""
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
        extra_metrics = f" | RSI14={sig_data.get('rsi14')} | EMA25={sig_data.get('ema25')} | Candle={sig_data.get('open_relation')}"
    else:
        extra_metrics = f" | EMA20={sig_data.get('ema20')}"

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
    """AI Verdict से HIGH, MEDIUM, या AVOID टैग निकालें।"""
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


def send_telegram_raw(msg):
    """Telegram पर कोई भी Markdown मैसेज भेजने का हेल्पर।"""
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        return False
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage"
    payload = json.dumps({
        "chat_id": TELEGRAM_CHAT_ID,
        "text": msg,
        "parse_mode": "Markdown",
    }).encode("utf-8")
    req = urllib.request.Request(url, data=payload, headers={"Content-Type": "application/json"})
    try:
        urllib.request.urlopen(req, timeout=8)
        return True
    except Exception as e:
        print(f"Telegram send failed: {e}")
        return False


def send_telegram_alert(symbol, interval, data, source="LIVE", exchange="NSE"):
    """BUY या SELL सिग्नल आने पर Bull vs Bear + Risk Manager Verdict के साथ Telegram पर अलर्ट भेजें।"""
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        return
    if data.get("signal") not in ("BUY", "SELL"):
        return

    ai_note = data.get("ai_verdict") or ""
    risk_rating = data.get("risk_rating") or _extract_risk_rating(ai_note)

    # यदि Risk Manager ने AVOID/TRAP कहा है और SKIP_AVOID_ALERTS चालू है, तो अलर्ट रोक दें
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

    msg = (
        f"*{tag} ({exch_badge}) | {emoji}: {symbol} ({interval}m)*\n"
        f"🏅 *Rating:* `{rating_badge}`\n"
        f"🕒 Candle End: `{data.get('candle_end_ist')}`\n"
        f"{ind_line}"
        f"📊 Volume Ratio: `{data.get('vol_ratio', 'N/A')}x`\n"
        f"🛑 Trailing SL: `{data.get('trailing_sl')}`\n"
        f"🎯 Target (1:2): `{data.get('target_2r')}`\n\n"
        f"🧠 *Multi-Agent Debate:*\n{ai_note}"
    )
    send_telegram_raw(msg)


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
        return INDEX_TOKENS[sym], "NSE"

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
            closes = [float(c[4]) for c in candles]
            k = 2 / (20 + 1)
            ema = sum(closes[:20]) / 20
            for c in closes[20:]:
                ema = (c * k) + (ema * (1 - k))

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
                "date": today, "ema20": round(ema, 2),
                "min_iv": min_v, "max_iv": max_v, "series": sorted(hv_series)
            }
            return _historical_cache[sym]
    except Exception:
        pass

    fallback = {"date": today, "ema20": 0.0, "min_iv": 15.0, "max_iv": 45.0, "series": []}
    _historical_cache[sym] = fallback
    return fallback


def fetch_nifty_top20_data():
    """NIFTY Top 20 स्टॉक्स का लाइव LTP, Change%, EMA-20 और Trend निकालें।"""
    with _scan_lock:
        a, rows = api(), master()
        token_map = {}
        for sym in NIFTY_TOP_20:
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

            results.append({
                "symbol": sym,
                "ltp": round(ltp, 2),
                "change_pct": change_pct,
                "ema20": ema20,
                "trend": trend,
            })

    results.sort(key=lambda x: x["change_pct"], reverse=True)
    return results


def generate_and_send_morning_brief():
    """सुबह 9:00 AM IST पर NIFTY Top 20 ब्रेथ, ताज़ा खबरें और AI Market Summary Telegram पर भेजें।"""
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

    sent = send_telegram_raw(msg)
    return {
        "sent": sent,
        "date": today_label,
        "breadth": {"uptrend": len(up_list), "downtrend": len(down_list), "sideways": len(side_list)},
        "headlines": news_snippets[:4],
        "ai_summary": ai_summary,
    }


def _morning_brief_loop():
    """बैकग्राउंड शेड्यूलर: सोमवार-शुक्रवार ठीक 09:00 AM IST पर Morning Brief भेजे।"""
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


# ---- Custom 15-Minute Strategy (RSI 14 + EMA 25 + Open=Low/High) ----
def _calc_wilder_rsi(closes, period=14):
    """Wilder's Smoothing से RSI(14) कैलकुलेट करें (TradingView जैसा सटीक)।"""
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
    """दिए गए क्लोज़ प्राइस से ताज़ा EMA(25) निकालें।"""
    if len(closes) < period:
        return None
    k = 2.0 / (period + 1)
    ema = sum(closes[:period]) / period
    for price in closes[period:]:
        ema = (price * k) + (ema * (1.0 - k))
    return round(ema, 2)


def evaluate_custom_15m_strategy(candles, now_ist, tolerance_pct=0.0, first_candle_only=False):
    """
    Custom 15-Min Strategy:
    BUY : RSI(14) > 58 AND Open == Low (within tolerance) AND Close > EMA(25)
    SELL: RSI(14) < 40 AND Open == High (within tolerance) AND Close < EMA(25)
    """
    if not candles or len(candles) < 30:
        return {"signal": "UNAVAILABLE", "status": "Insufficient 15m candles"}

    closed = []
    for c in candles:
        ts = dt.datetime.fromisoformat(str(c[0]))
        if ts.tzinfo is None:
            ts = ts.replace(tzinfo=IST)
        else:
            ts = ts.astimezone(IST)
        candle_end = ts + dt.timedelta(minutes=15)
        if candle_end <= now_ist:
            closed.append((ts, candle_end, float(c[1]), float(c[2]), float(c[3]), float(c[4]), float(c[5])))

    if len(closed) < 30:
        return {"signal": "UNAVAILABLE", "status": "Not enough closed candles"}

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
    closes = [r[5] for r in sub_candles]
    vols = [r[6] for r in sub_candles]

    rsi14 = _calc_wilder_rsi(closes, 14)
    ema25 = _calc_ema_last(closes, 25)
    if rsi14 is None or ema25 is None:
        return {"signal": "UNAVAILABLE", "status": "Indicator warmup incomplete"}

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
        "open_relation": "OPEN=LOW" if is_open_low else ("OPEN=HIGH" if is_open_high else "WICK"),
        "vol_ratio": vol_ratio,
        "atr14": atr14,
        "trailing_sl": sl_price,
        "target_2r": target_2r,
        "status": ", ".join(reasons) if reasons else "Scanned",
    }


def _scan_watchlist_background(is_nse_open=True, run_custom_15m=False):
    """वॉचलिस्ट स्कैनर: रेगुलर 5m/15m सिग्नल और कस्टम 15m स्ट्रैटेजी (RSI+EMA25+O=L/H) दोनों को चेक करे।"""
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

            # 1) रेगुलर इंट्राडे सिग्नल चेक
            if payload.get("status"):
                sig_data = signal_from_candles(payload.get("data") or [], now, interval)
                if sig_data.get("signal") in ("BUY", "SELL"):
                    news_info = get_news_sentiment(symbol, exchange=exchange)
                    verdict = get_ai_reasoning_verdict(
                        symbol, interval, sig_data, news_info.get("headlines", []), exchange=exchange
                    )
                    sig_data["ai_verdict"] = verdict
                    sig_data["risk_rating"] = _extract_risk_rating(verdict)
                    send_telegram_alert(symbol, interval, sig_data, source="AUTO", exchange=exchange)
                    log_bot(f"📡 Auto-Scan ({exchange}): {symbol} ({interval}m) -> {sig_data['signal']} [{sig_data['risk_rating']}]")

            # 2) कस्टम 15-मिनट स्ट्रैटेजी (RSI>58/40 + EMA25 + Open=Low/High) चेक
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
    """बैकग्राउंड लूप: सोमवार-शुक्रवार 09:00 AM से 11:30 PM IST तक हर 5 मिनट पर वॉचलिस्ट स्कैन करे।"""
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
        except Exception as e:
            print(f"Intraday auto-scan loop error: {e}")


threading.Thread(target=_morning_brief_loop, daemon=True).start()
threading.Thread(target=_intraday_auto_scan_loop, daemon=True).start()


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
    return {
        "symbol": sym, "spot": spot, "expiry": exp.isoformat(), "days": days_to_exp,
        "ema20": ema20, "pcr": pcr, "max_pain": max_pain,
        "headlines": news_info.get("headlines", []),
        "warnings": warn, "picks": picks[:8]
    }


# ---- Background Auto Bot Loop (Paper Trade, Trailing SL, Time Exit & Kill Switch) ----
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


@app.get("/api/test-ai-alert")
def test_ai_alert(symbol: str = "CRUDEOIL", x_key: str = Header(default="")):
    if APP_TOKEN and x_key != APP_TOKEN:
        raise HTTPException(401, "galat password")

    sym = symbol.strip().upper() or "CRUDEOIL"
    exch = "MCX" if sym in ("CRUDEOIL", "NATURALGAS", "GOLD", "GOLDM", "SILVER", "SILVERM", "COPPER", "ZINC") else "NSE"
    news_info = get_news_sentiment(sym, exchange=exch)
    headlines = news_info.get("headlines", [])

    sample_sig = {
        "candle_end_ist": dt.datetime.now(IST).isoformat(timespec="minutes"),
        "close": 5840.00 if exch == "MCX" else 1320.50,
        "ema20": 5855.00 if exch == "MCX" else 1325.00,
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
    if APP_TOKEN and x_key != APP_TOKEN:
        raise HTTPException(401, "galat password")
    try:
        res = generate_and_send_morning_brief()
        return {"status": "ok", **res}
    except Exception as e:
        reset_session()
        raise HTTPException(500, f"Morning brief error: {str(e)[:150]}")


@app.get("/api/nifty-top20")
def nifty_top20_tracker(x_key: str = Header(default="")):
    if APP_TOKEN and x_key != APP_TOKEN:
        raise HTTPException(401, "galat password")

    try:
        results = fetch_nifty_top20_data()
        return {"updated_ist": dt.datetime.now(IST).strftime("%H:%M:%S"), "stocks": results}
    except Exception as e:
        reset_session()
        raise HTTPException(500, f"Nifty Top 20 fetch error: {str(e)[:150]}")


@app.get("/api/scan")
def scan(symbols: str = "NIFTY,BANKNIFTY", min_days: int = 3, x_key: str = Header(default="")):
    if APP_TOKEN and x_key != APP_TOKEN:
        raise HTTPException(401, "galat password")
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
    if not APP_TOKEN:
        raise HTTPException(503, "Scanner access token is not configured")
    if x_key != APP_TOKEN:
        raise HTTPException(401, "Invalid scanner access token")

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
                sig_data = signal_from_candles(payload.get("data") or [], now, interval)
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

    return {"as_of_ist": now.isoformat(timespec="seconds"), "results": results}


@app.get("/api/custom-strategy")
def custom_strategy_scan(
    symbols: str = "RELIANCE,SBIN,INFY,HDFCBANK,CRUDEOIL,NATURALGAS",
    tolerance: float = 0.0,
    first_only: bool = False,
    x_key: str = Header(default=""),
):
    if APP_TOKEN and x_key != APP_TOKEN:
        raise HTTPException(401, "Invalid scanner access token")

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


@app.get("/")
def home():
    return FileResponse(os.path.join(os.path.dirname(__file__), "index.html"))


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
    if APP_TOKEN and x_key != APP_TOKEN:
        raise HTTPException(401, "galat password")
    with _auto_lock:
        old = _auto["ts"] is None or time.time() - _auto["ts"] > 900
        if not _auto["running"] and (refresh or old):
            _auto.update(running=True, ts=time.time())
            threading.Thread(target=_auto_run, daemon=True).start()
    return {k: _auto[k] for k in ("running", "done", "total", "updated", "picks", "errors")}


# ---- Bot API Endpoints ----
@app.get("/api/bot/status")
def bot_status(x_key: str = Header(default="")):
    if APP_TOKEN and x_key != APP_TOKEN:
        raise HTTPException(401, "galat password")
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
    if APP_TOKEN and x_key != APP_TOKEN:
        raise HTTPException(401, "galat password")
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
    if APP_TOKEN and x_key != APP_TOKEN:
        raise HTTPException(401, "galat password")
    with _bot_lock:
        _bot_state["kill_switch_triggered"] = False
        log_bot("🔓 Kill Switch manually overridden by user.")
    return {"status": "success"}


@app.post("/api/bot/execute")
def execute_trade_pick(pick: dict, x_key: str = Header(default="")):
    if APP_TOKEN and x_key != APP_TOKEN:
        raise HTTPException(401, "galat password")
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
    if APP_TOKEN and x_key != APP_TOKEN:
        raise HTTPException(401, "galat password")
    _close_active_trade(reason="MANUAL_SQUARE_OFF")
    return {"status": "success"}


# ---- Automated Historical Backtest Endpoint ----
@app.post("/api/backtest")
def calculate_pnl(data: dict, x_key: str = Header(default="")):
    if APP_TOKEN and x_key != APP_TOKEN:
        raise HTTPException(status_code=401, detail="Unauthorized")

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
