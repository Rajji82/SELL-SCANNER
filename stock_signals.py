"""Closed NSE intraday candles, exact EMA20, Volume Filter, and ATR Stop-Loss."""

import datetime as dt
import math

IST = dt.timezone(dt.timedelta(hours=5, minutes=30))
EMA_PERIOD = 20
ALPHA = 2 / (EMA_PERIOD + 1)
ATR_PERIOD = 14
ATR_MULTIPLIER = 1.5
VOL_MULTIPLIER = 1.2
MIN_BARS = 100


def closed_bars(candles, now, interval):
    """Store closed OHLCV bars: (start, high, low, close, volume)."""
    by_start = {}
    for candle in candles:
        try:
            start = dt.datetime.fromisoformat(candle[0])
            start = start.replace(tzinfo=IST) if start.tzinfo is None else start.astimezone(IST)
            high = float(candle[2])
            low = float(candle[3])
            close = float(candle[4])
            volume = float(candle[5]) if len(candle) > 5 and candle[5] is not None else 0.0
        except (IndexError, TypeError, ValueError):
            continue

        if (start + interval <= now
                and all(math.isfinite(x) and x > 0 for x in (high, low, close))
                and math.isfinite(volume) and volume >= 0):
            by_start[start] = (high, low, close, volume)

    return sorted(by_start.items())


def calculate_ema_and_atr(bars):
    """TradingView-accurate SMA-seeded EMA20 and Wilder's ATR14."""
    ema = sum(ohlcv[2] for _, ohlcv in bars[:EMA_PERIOD]) / EMA_PERIOD
    prev_ema = ema
    for _, (_, _, close, _) in bars[EMA_PERIOD:]:
        prev_ema = ema
        ema += ALPHA * (close - ema)

    true_ranges = []
    for i in range(1, len(bars)):
        high, low, _, _ = bars[i][1]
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
    """Return EMA20 crossover signal with Volume filter and ATR trailing SL."""
    interval = dt.timedelta(minutes=minutes)
    bars = closed_bars(candles, now, interval)
    if len(bars) < MIN_BARS:
        return {"signal": "NEED DATA", "status": "Insufficient closed candles"}

    previous_start, (_, _, previous_close, _) = bars[-2]
    start, (high, low, close, current_vol) = bars[-1]
    ended = start + interval

    prev_ema, current_ema, atr = calculate_ema_and_atr(bars)

    past_vols = [ohlcv[3] for _, ohlcv in bars[-21:-1]]
    avg_vol = sum(past_vols) / len(past_vols) if past_vols else 0
    vol_ratio = round(current_vol / avg_vol, 2) if avg_vol > 0 else 0

    signal = "WAIT"
    status = "OK"
    if now - ended >= interval:
        signal, status = "STALE", "No recent closed candle"
    elif start - previous_start != interval:
        signal, status = "NEED DATA", "Previous consecutive candle missing"
    else:
        raw_signal = crossover(previous_close, prev_ema, close, current_ema)
        if raw_signal != "WAIT":
            if avg_vol > 0 and current_vol < (avg_vol * VOL_MULTIPLIER):
                signal = "WAIT"
                status = f"Low Volume ({vol_ratio}x)"
            else:
                signal = raw_signal

    sl_distance = atr * ATR_MULTIPLIER
    if signal == "BUY":
        trailing_sl = round(close - sl_distance, 2)
        target_2r = round(close + (sl_distance * 2), 2)
    elif signal == "SELL":
        trailing_sl = round(close + sl_distance, 2)
        target_2r = round(close - (sl_distance * 2), 2)
    else:
        trailing_sl = round(close + sl_distance, 2) if close < current_ema else round(close - sl_distance, 2)
        target_2r = None

    return {
        "candle_end_ist": ended.isoformat(timespec="minutes"),
        "prev_close": previous_close,
        "prev_ema20": round(prev_ema, 2),
        "close": close,
        "ema20": round(current_ema, 2),
        "atr14": round(atr, 2),
        "vol_ratio": vol_ratio,
        "signal": signal,
        "trailing_sl": trailing_sl,
        "target_2r": target_2r,
        "status": status,
    }


def daily_signal_history(candles, now, report_days):
    """Reconstruct 15-minute crossovers using exact EMA20 and grade the next close."""
    interval = dt.timedelta(minutes=15)
    bars = closed_bars(candles, now, interval)
    if len(bars) < MIN_BARS:
        return None

    first_date = now.date() - dt.timedelta(days=report_days - 1)
    ema = sum(ohlcv[2] for _, ohlcv in bars[:EMA_PERIOD]) / EMA_PERIOD
    previous_start, (_, _, previous_close, _) = bars[EMA_PERIOD - 1]
    results = []

    for index, (start, (_, _, close, _)) in enumerate(bars[EMA_PERIOD:], start=EMA_PERIOD):
        next_ema = ema + ALPHA * (close - ema)
        if (index >= MIN_BARS - 1 and start.date() >= first_date
                and start - previous_start == interval):
            signal = crossover(previous_close, ema, close, next_ema)
            if signal != "WAIT":
                next_start, next_ohlcv = bars[index + 1] if index + 1 < len(bars) else (None, None)
                next_close = next_ohlcv[2] if next_ohlcv else None
                outcome = "PENDING"
                if next_start == start + interval and next_start.date() == start.date():
                    hit = next_close > close if signal == "BUY" else next_close < close
                    outcome = "HIT" if hit else "MISS"
                else:
                    next_close = None
                results.append({
                    "trade_date": start.date().isoformat(),
                    "candle_end_ist": (start + interval).isoformat(timespec="minutes"),
                    "signal": signal,
                    "event_close": close,
                    "next_close": next_close,
                    "outcome": outcome,
                })
        previous_start, previous_close, ema = start, close, next_ema
    return results
