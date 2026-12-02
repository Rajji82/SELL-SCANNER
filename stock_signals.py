"""Closed NSE intraday candles, exact EMA20, and ATR-based Stop-Loss for Excel."""

import datetime as dt
import math

IST = dt.timezone(dt.timedelta(hours=5, minutes=30))
EMA_PERIOD = 20
ALPHA = 2 / (EMA_PERIOD + 1)
ATR_PERIOD = 14
ATR_MULTIPLIER = 1.5  # Trailing SL ke liye multiplier (1.5x ya 2.0x)
MIN_BARS = 100


def closed_bars(candles, now, interval):
    """Store closed OHLC bars: (start, high, low, close)."""
    by_start = {}
    for candle in candles:
        try:
            start = dt.datetime.fromisoformat(candle[0])
            start = start.replace(tzinfo=IST) if start.tzinfo is None else start.astimezone(IST)
            high = float(candle[2])
            low = float(candle[3])
            close = float(candle[4])
        except (IndexError, TypeError, ValueError):
            continue

        if (start + interval <= now
                and all(math.isfinite(x) and x > 0 for x in (high, low, close))):
            by_start[start] = (high, low, close)

    return sorted(by_start.items())


def calculate_ema_and_atr(bars):
    """TradingView-accurate SMA-seeded EMA20 and Wilder's ATR14."""
    # 1. Exact EMA20 (First 20 closes ka SMA lekar start karein)
    ema = sum(ohlc[2] for _, ohlc in bars[:EMA_PERIOD]) / EMA_PERIOD
    prev_ema = ema
    for _, (_, _, close) in bars[EMA_PERIOD:]:
        prev_ema = ema
        ema += ALPHA * (close - ema)

    # 2. Exact ATR14 (True Range + Wilder's Smoothing)
    true_ranges = []
    for i in range(1, len(bars)):
        high, low, _ = bars[i][1]
        prev_close = bars[i - 1][1][2]
        tr = max(
            high - low,
            abs(high - prev_close),
            abs(low - prev_close),
        )
        true_ranges.append(tr)

    atr = sum(true_ranges[:ATR_PERIOD]) / ATR_PERIOD
    for tr in true_ranges[ATR_PERIOD:]:
        atr = ((atr * (ATR_PERIOD - 1)) + tr) / ATR_PERIOD

    return prev_ema, ema, atr


def crossover(previous_close, previous_ema, close, ema):
    if previous_close <= previous_ema and close > ema:
        return "BUY"
    if previous_close >= previous_ema and close < ema:
        return "SELL"
    return "WAIT"


def signal_from_candles(candles, now, minutes=5):
    """Return EMA20 crossover signal with ATR trailing SL and 1:2 target."""
    interval = dt.timedelta(minutes=minutes)
    bars = closed_bars(candles, now, interval)
    if len(bars) < MIN_BARS:
        return {"signal": "NEED DATA", "status": "Insufficient closed candles"}

    previous_start, (_, _, previous_close) = bars[-2]
    start, (high, low, close) = bars[-1]
    ended = start + interval

    prev_ema, current_ema, atr = calculate_ema_and_atr(bars)

    signal = "WAIT"
    status = "OK"
    if now - ended >= interval:
        signal, status = "STALE", "No recent closed candle"
    elif start - previous_start != interval:
        signal, status = "NEED DATA", "Previous consecutive candle missing"
    else:
        signal = crossover(previous_close, prev_ema, close, current_ema)

    # Trailing Stop-Loss & Risk-Reward Target calculation
    sl_distance = atr * ATR_MULTIPLIER
    if signal == "BUY":
        trailing_sl = round(close - sl_distance, 2)
        target_2r = round(close + (sl_distance * 2), 2)
    elif signal == "SELL":
        trailing_sl = round(close + sl_distance, 2)
        target_2r = round(close - (sl_distance * 2), 2)
    else:
        # Active position tracking ke liye reference trailing levels
        trailing_sl = round(close + sl_distance, 2) if close < current_ema else round(close - sl_distance, 2)
        target_2r = None

    return {
        "candle_end_ist": ended.isoformat(timespec="minutes"),
        "prev_close": previous_close,
        "prev_ema20": round(prev_ema, 2),
        "close": close,
        "ema20": round(current_ema, 2),
        "atr14": round(atr, 2),
        "signal": signal,
        "trailing_sl": trailing_sl,
        "target_2r": target_2r,
        "status": status,
    }
