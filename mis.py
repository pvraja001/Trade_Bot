import argparse
import math
import csv
import io
import json
import logging
import os
import random
import re
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from collections import deque
from datetime import datetime, time as dt_time, timedelta
from http import HTTPStatus
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Callable, Deque, Dict, List, Optional, Set, Tuple
from zoneinfo import ZoneInfo
import smtplib

try:
    from dotenv import load_dotenv
except Exception:
    load_dotenv = None

try:
    import numpy as np
    HAS_NUMPY = True
except ImportError:
    HAS_NUMPY = False

try:
    from SmartApi import SmartConnect
except ImportError:
    try:
        from smartapi.smartConnect import SmartConnect
    except ImportError:
        try:
            from smartapi import SmartConnect
        except ImportError:
            SmartConnect = None  # type: ignore


def _env_bool(name: str, default: bool) -> bool:
    raw = os.getenv(name)
    if raw is None:
        return default
    return raw.strip().lower() in ("1", "true", "yes", "on")


def _env_float(name: str, default: float) -> float:
    raw = os.getenv(name)
    if raw is None or not raw.strip():
        return default
    try:
        return float(raw.strip())
    except ValueError:
        return default


def _env_int(name: str, default: int) -> int:
    raw = os.getenv(name)
    if raw is None or not raw.strip():
        return default
    try:
        return int(raw.strip())
    except ValueError:
        return default


def _env_list(name: str, default: Tuple[str, ...]) -> Tuple[str, ...]:
    raw = os.getenv(name)
    if raw is None:
        return default
    items = tuple(part.strip() for part in raw.split(",") if part.strip())
    return items or default


IST = ZoneInfo("Asia/Kolkata")
BASE_DIR = Path(__file__).resolve().parent
LOG_DIR = Path.home() / "logs"
ENV_PATH = BASE_DIR / ".env"


def _load_env_early() -> None:
    """Load .env before config reads. Existing env vars always win."""
    # override=False preserves existing environment variable overrides
    if load_dotenv is not None:
        load_dotenv(dotenv_path=ENV_PATH, override=False)
        return
    # Fallback parser if python-dotenv is unavailable
    if not ENV_PATH.exists():
        return
    for raw_line in ENV_PATH.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        key, val = line.split("=", 1)
        key = key.strip()
        val = val.strip().strip('"').strip("'")
        if key and key not in os.environ:
            os.environ[key] = val


def _normalize_env_aliases() -> None:
    key_aliases = {
        "SMARTAPI_API_KEY": ("ANGELONE_API_KEY", "api_key"),
        "SMARTAPI_CLIENT_CODE": ("ANGELONE_CLIENT_CODE", "username"),
        "SMARTAPI_MPIN": ("ANGELONE_PIN", "ANGELONE_MPIN", "pwd"),
        "SMARTAPI_TOTP_SECRET": ("ANGELONE_TOTP_SECRET", "token"),
    }
    for target, sources in key_aliases.items():
        if not os.getenv(target, "").strip():
            for src in sources:
                src_val = os.getenv(src, "").strip()
                if src_val:
                    os.environ[target] = src_val
                    break


_load_env_early()
_normalize_env_aliases()
MASTER_CSV_CANDIDATES = [
    BASE_DIR / "src" / "angel_one_mcp" / "mappings" / "angelOneMaster" / "master_mapping.csv",
    BASE_DIR / "src" / "angel_one_mcp" / "mappings" / "angelOneMaster" / "master_mapping_default.csv",
]
# The Angel scrip master is newer/more complete than the bundled CSV and
# includes NSE-only symbols such as MARSONS-EQ, MAHACOAL-EQ and VEEGALAND-EQ.
MASTER_JSON_CANDIDATES = [
    BASE_DIR / ".scrip_master_cache.json",
    BASE_DIR / "scrip_master_cache.json",
    Path.home() / ".cache" / "angelone" / "scrip_master.json",
]

# --- Trading & Risk Configuration ---
DRY_RUN: bool = True
DAILY_BUDGET_INR: float = 15000.0
LEVERAGE: float = 4.0
MAX_CONCURRENT_POSITIONS: int = 5
# Deploy at most 90% of the daily margin budget. With a ₹15,000 budget the
# usable margin is ₹13,000; sizing across the normal 5-position working set
# means three full positions consume ~90% of the budget.
MARGIN_UTILIZATION_PCT: float = _env_float("MARGIN_UTILIZATION_PCT", 0.90)
USABLE_MARGIN_INR: float = round(
    DAILY_BUDGET_INR * max(0.0, min(1.0, MARGIN_UTILIZATION_PCT)), 2
)
MARGIN_SIZING_SLOTS: int = _env_int("MARGIN_SIZING_SLOTS", 3)
# 8% lot-rounding headroom: whole-share quantities often round down, so the
# per-trade cap has a little slack to still reach ~90% of the daily budget.
# The global USABLE_MARGIN_INR clamp below is the hard 90% ceiling.
MARGIN_LOT_ROUNDING_HEADROOM: float = _env_float(
    "MARGIN_LOT_ROUNDING_HEADROOM", 0.08
)
MAX_CAPITAL_PER_TRADE_INR: float = _env_float(
    "MAX_CAPITAL_PER_TRADE_INR",
    round(
        USABLE_MARGIN_INR
        / max(1, MARGIN_SIZING_SLOTS)
        * (1.0 + max(0.0, MARGIN_LOT_ROUNDING_HEADROOM)),
        2,
    ),
)
MIN_AFFORDABLE_SHARES: int = 2
# Scalping profile: a small per-share target relative to a wider stop gives a
# high hit rate (>=90% on the 4-day grid). The trade-off is that each loss is
# several times larger than each win, so one bad trade can undo many wins.
MIN_TARGET_PER_SHARE: float = _env_float("MIN_TARGET_PER_SHARE", 0.40)
MAX_GAP_PCT: float = _env_float("MAX_GAP_PCT", 3.0)
# Quality gates, tuned with the 4-day offline grid in scripts/backtest_grid.py.
# The "relaxed" profile roughly 5x'd trade count over the old strict defaults
# while keeping a ~50% hit rate and positive net P&L. It still sits out clearly
# bearish days (2026-12-02/03) because the sector gate stays in place.
MIN_SECTOR_INDEX_PCT: float = _env_float("MIN_SECTOR_INDEX_PCT", -0.55)
MAX_TOP_WICK_RATIO: float = _env_float("MAX_TOP_WICK_RATIO", 0.35)
MIN_RSI: float = _env_float("MIN_RSI", 48.0)
MAX_RSI: float = _env_float("MAX_RSI", 72.0)
# Participation gates: require some volume expansion (>=1.15x the 10-bar
# average) and a real breakout (>=0.22%). Tighter values starved the scanner
# of entries without improving win rate.
MIN_VOLUME_RATIO: float = _env_float("MIN_VOLUME_RATIO", 1.15)
MIN_BAR_VOLUME: int = 500
# Require the breakout to clear the prior bar high by a meaningful margin.
MIN_BREAKOUT_PCT: float = _env_float("MIN_BREAKOUT_PCT", 0.22)
MAX_VWAP_EXT_PCT: float = 2.00
# MACD confirmation: only enter when the MACD line is above its signal line
# (bullish) or is below it but within this % of price and closing the gap
# (about to crossover).
MACD_FAST_PERIOD: int = _env_int("MACD_FAST_PERIOD", 12)
MACD_SLOW_PERIOD: int = _env_int("MACD_SLOW_PERIOD", 26)
MACD_SIGNAL_PERIOD: int = _env_int("MACD_SIGNAL_PERIOD", 9)
MACD_MIN_CLOSES: int = _env_int("MACD_MIN_CLOSES", 7)
MACD_CROSS_TOLERANCE_PCT: float = _env_float("MACD_CROSS_TOLERANCE_PCT", 0.20)
# A cross below the zero line can be a bear-market bounce, but it is also
# exactly where "MACD slightly below signal, rising into a bullish crossover"
# happens. Default off so that setup is allowed; set MACD_REQUIRE_POSITIVE_LINE=1
# to require the MACD line to be above zero as an extra quality filter.
MACD_REQUIRE_POSITIVE_LINE: bool = _env_bool("MACD_REQUIRE_POSITIVE_LINE", False)
MAX_TRADES_PER_SCAN: int = 3  # Max trades per scan (was 1)

# --- Opening Range Breakout (ORB) strategy profile ---
# Active by default. Uses 09:15-09:35 ORH/ORL with RSI/MACD/VWAP/Supertrend.
ORB_STRATEGY: bool = _env_bool("ORB_STRATEGY", True)
ORB_WINDOW_START = dt_time(9, 15)
ORB_WINDOW_END = dt_time(9, 35)  # exclusive: bars at 09:15,09:20,09:25,09:30
ORB_EVAL_START = dt_time(9, 35)   # evaluate on bar close at/after 09:35
ORB_RSI_MIN: float = _env_float("ORB_RSI_MIN", 52.0)
ORB_RSI_MAX: float = _env_float("ORB_RSI_MAX", 60.0)
ORB_MACD_FAST: int = _env_int("ORB_MACD_FAST", 2)
ORB_MACD_SLOW: int = _env_int("ORB_MACD_SLOW", 5)
ORB_MACD_SIGNAL: int = _env_int("ORB_MACD_SIGNAL", 5)
ORB_SUPERTREND_PERIOD: int = _env_int("ORB_SUPERTREND_PERIOD", 10)
ORB_SUPERTREND_MULT: float = _env_float("ORB_SUPERTREND_MULT", 3.0)
ORB_PSAR_AF_START: float = _env_float("ORB_PSAR_AF_START", 0.02)
ORB_PSAR_AF_STEP: float = _env_float("ORB_PSAR_AF_STEP", 0.02)
ORB_PSAR_AF_MAX: float = _env_float("ORB_PSAR_AF_MAX", 0.2)
ORB_MIN_VOLUME_RATIO: float = _env_float("ORB_MIN_VOLUME_RATIO", 1.0)
ORB_ENTRY_MIN_CONDITIONS: int = _env_int("ORB_ENTRY_MIN_CONDITIONS", 4)
# Late-entry guards: the signal bar must contain the ORH cross, and the fill must
# stay within this % above ORH (0 disables the extension cap).
ORB_REQUIRE_FRESH_CROSS: bool = _env_bool("ORB_REQUIRE_FRESH_CROSS", True)
ORB_MAX_BREAKOUT_EXTENSION_PCT: float = _env_float("ORB_MAX_BREAKOUT_EXTENSION_PCT", 1.5)
# Optional 10-minute trend confirmation, derived locally from cached 5-minute bars
# (no extra API requests). Off by default so the base strategy is unchanged.
ORB_TREND_CONFIRM: bool = _env_bool("ORB_TREND_CONFIRM", False)
ORB_TREND_MIN_BARS: int = _env_int("ORB_TREND_MIN_BARS", 2)
ORB_RISK_PER_TRADE_INR: float = _env_float("ORB_RISK_PER_TRADE_INR", 100.0)
ORB_MAX_NOTIONAL_PER_TRADE_INR: float = _env_float("ORB_MAX_NOTIONAL_PER_TRADE_INR", MAX_CAPITAL_PER_TRADE_INR)
ORB_MAX_TRADES_PER_DAY: int = _env_int("ORB_MAX_TRADES_PER_DAY", 5)
ORB_MAX_CONCURRENT: int = _env_int("ORB_MAX_CONCURRENT", 3)
ORB_MAX_ENTRIES_PER_SYMBOL_PER_DAY: int = _env_int("ORB_MAX_ENTRIES_PER_SYMBOL_PER_DAY", 1)
ORB_DAILY_LOSS_CAP_INR: float = _env_float("ORB_DAILY_LOSS_CAP_INR", 250.0)
ORB_MAX_ENTRY_SLIPPAGE_PCT: float = _env_float("ORB_MAX_ENTRY_SLIPPAGE_PCT", 0.05)

# --- Improved strategy profile (opt-in; live defaults unchanged) ----------
# Everything below only takes effect when IMPROVED_STRATEGY=true, which the
# comparison harness sets for backtests. Live trading keeps the existing
# behaviour until the user approves the improved profile.
IMPROVED_STRATEGY: bool = _env_bool("IMPROVED_STRATEGY", False)
IMPROVED_RISK_PER_TRADE_INR: float = _env_float("IMPROVED_RISK_PER_TRADE_INR", 75.0)
IMPROVED_MAX_CONCURRENT: int = _env_int("IMPROVED_MAX_CONCURRENT", 2)
IMPROVED_MAX_TRADES_PER_DAY: int = _env_int("IMPROVED_MAX_TRADES_PER_DAY", 3)
IMPROVED_MAX_DAILY_LOSS_INR: float = _env_float("IMPROVED_MAX_DAILY_LOSS_INR", 175.0)
IMPROVED_MAX_CONSECUTIVE_LOSSES: int = _env_int("IMPROVED_MAX_CONSECUTIVE_LOSSES", 3)
IMPROVED_DEPLOY_CAPITAL_PCT: float = _env_float("IMPROVED_DEPLOY_CAPITAL_PCT", 0.50)
# Stop / target construction.
IMPROVED_USE_ATR_STOP: bool = _env_bool("IMPROVED_USE_ATR_STOP", True)
IMPROVED_ATR_PERIOD: int = _env_int("IMPROVED_ATR_PERIOD", 14)
IMPROVED_ATR_STOP_MULT: float = _env_float("IMPROVED_ATR_STOP_MULT", 1.2)
IMPROVED_MIN_STOP_PCT: float = _env_float("IMPROVED_MIN_STOP_PCT", 0.010)
IMPROVED_MAX_STOP_PCT: float = _env_float("IMPROVED_MAX_STOP_PCT", 0.025)
IMPROVED_TARGET_MODE: str = os.getenv("IMPROVED_TARGET_MODE", "R").strip().upper()
# 0.5R was the best robust target in the comparison (92.3% win, PF 4.87,
# max drawdown ₹52 vs ₹251 for the existing profile). Try 0.75/1.0/ATR via env.
IMPROVED_TARGET_R: float = _env_float("IMPROVED_TARGET_R", 0.5)

IMPROVED_ATR_TARGET_MULT: float = _env_float("IMPROVED_ATR_TARGET_MULT", 1.5)
# Trade management.
IMPROVED_BREAKEVEN_AFTER_R: float = _env_float("IMPROVED_BREAKEVEN_AFTER_R", 0.5)
IMPROVED_TRAIL_AFTER_R: float = _env_float("IMPROVED_TRAIL_AFTER_R", 0.5)
IMPROVED_TRAIL_ATR_MULT: float = _env_float("IMPROVED_TRAIL_ATR_MULT", 0.5)
IMPROVED_MOMENTUM_EXIT: bool = _env_bool("IMPROVED_MOMENTUM_EXIT", True)
IMPROVED_MOMENTUM_MIN_PROFIT_R: float = _env_float("IMPROVED_MOMENTUM_MIN_PROFIT_R", 0.20)
# Entry quality.
IMPROVED_MAX_CHASE_ATR: float = _env_float("IMPROVED_MAX_CHASE_ATR", 2.5)
IMPROVED_MAX_CHASE_LOOKBACK: int = _env_int("IMPROVED_MAX_CHASE_LOOKBACK", 6)
IMPROVED_MIN_NET_PROFIT_MULT: float = _env_float("IMPROVED_MIN_NET_PROFIT_MULT", 2.5)
IMPROVED_ENTRY_CUTOFF = dt_time(14, 30)
IMPROVED_NIFTY_MIN_PCT: float = _env_float("IMPROVED_NIFTY_MIN_PCT", -0.25)
# Require the stock's sector index to be flat/positive when the improved
# profile is on. Momentum/activity stocks still bypass the sector gate.
IMPROVED_MIN_SECTOR_PCT: float = _env_float("IMPROVED_MIN_SECTOR_PCT", 0.0)
# Re-entry / confidence controls (configurable; defaults preserve existing behavior).
MAX_ENTRIES_PER_SYMBOL_PER_DAY: int = _env_int("MAX_ENTRIES_PER_SYMBOL_PER_DAY", 0)  # 0 = unlimited
IMPROVED_MAX_ENTRIES_PER_SYMBOL_PER_DAY: int = _env_int("IMPROVED_MAX_ENTRIES_PER_SYMBOL_PER_DAY", 1)
MIN_SIGNAL_CONFIDENCE: float = _env_float("MIN_SIGNAL_CONFIDENCE", 0.0)  # 0 = disabled
IMPROVED_MIN_SIGNAL_CONFIDENCE: float = _env_float("IMPROVED_MIN_SIGNAL_CONFIDENCE", 0.0)
CONFIDENCE_W_RSI: float = _env_float("CONFIDENCE_W_RSI", 15.0)
CONFIDENCE_W_MACD: float = _env_float("CONFIDENCE_W_MACD", 20.0)
CONFIDENCE_W_VWAP: float = _env_float("CONFIDENCE_W_VWAP", 15.0)
CONFIDENCE_W_VOLUME: float = _env_float("CONFIDENCE_W_VOLUME", 15.0)
CONFIDENCE_W_BREAKOUT: float = _env_float("CONFIDENCE_W_BREAKOUT", 20.0)
CONFIDENCE_W_SECTOR: float = _env_float("CONFIDENCE_W_SECTOR", 15.0)

# Simulated slippage applied by the comparison harness (percent of price per
# side). Zero by default so normal sims are unchanged.
SIM_SLIPPAGE_PCT: float = _env_float("SIM_SLIPPAGE_PCT", 0.0)


# --- Reinforcement Learning Configuration ---
# Keep RL off by default: rl_state.json has no learned history, so it only
# randomizes the entry gates each live scan and makes live diverge from the
# backtest. Set ENABLE_RL=true once it has been trained on recorded outcomes.
ENABLE_RL: bool = _env_bool("ENABLE_RL", False)
RL_REWARD_WINDOW: int = 20  # Number of recent trades to evaluate
RL_EXPLORATION_RATE: float = 0.2  # 20% exploration, 80% exploitation

# Unlimited MIS trades per day when MAX_TRADES_PER_DAY <= 0
MAX_TRADES_PER_DAY: int = 0
SYMBOL_REENTRY_COOLDOWN_SEC: int = 300
# High win-rate intraday profile (grid name "scalp_d"): target ~0.25R with a
# >=1.5% stop, favouring frequent small wins. Raise TARGET_RR_MULTIPLE and/or
# lower STOP_LOSS_MIN_PCT if you want bigger wins at a lower hit rate.
STOP_LOSS_MIN_PCT: float = _env_float("STOP_LOSS_MIN_PCT", 0.015)
TARGET_RR_MULTIPLE: float = _env_float("TARGET_RR_MULTIPLE", 0.25)
# Breakeven stops are disabled for the scalping profile: with a small target,
# charges turn a breakeven scratch into a net loss. Set BREAKEVEN_AFTER_R > 0
# to re-enable.
BREAKEVEN_AFTER_R: float = _env_float("BREAKEVEN_AFTER_R", 0.0)

PEAK_MORNING_START = dt_time(9, 15)
NO_ENTRY_BEFORE = dt_time(9, 25)
SIGNAL_MIN_BAR_TIME = dt_time(9, 20)
PEAK_MORNING_END = dt_time(11, 15)
PEAK_AFTERNOON_START = dt_time(13, 15)
PEAK_AFTERNOON_END = dt_time(15, 15)
# Stop taking new entries at 14:15 so the small target has time to be reached
# before the 15:10 square-off. Late entries were the main source of losses.
AFTERNOON_ENTRY_CUTOFF = dt_time(14, 15)
SQUAREOFF_TIME = dt_time(15, 10)
MARKET_CLOSE = dt_time(15, 30)

POLL_INTERVAL_SEC: float = 5.0
# SmartAPI historical candles: 2/sec, 40/min, 2,000/hour per client code.
# Keep a safety margin below all three limits.
CANDLE_MIN_INTERVAL_SEC: float = _env_float("CANDLE_MIN_INTERVAL_SEC", 3.2)
CANDLE_MAX_PER_MINUTE: int = _env_int("CANDLE_MAX_PER_MINUTE", 30)
CANDLE_MAX_PER_HOUR: int = _env_int("CANDLE_MAX_PER_HOUR", 1500)
# Back off on 403/AB1021: retries are counted, so a throttle triggers a short
# cooldown instead of a same-second retry. The cap is deliberately small so one
# bad bucket cannot black out the rest of the session.
RATE_LIMIT_COOLDOWN_SEC: float = _env_float("RATE_LIMIT_COOLDOWN_SEC", 45.0)
MAX_RATE_LIMIT_COOLDOWN_SEC: float = _env_float("MAX_RATE_LIMIT_COOLDOWN_SEC", 180.0)
# Forget the throttle streak after this long without a rate limit, so one burst
# does not escalate to the maximum cooldown all day.
RATE_LIMIT_STREAK_RESET_SEC: float = _env_float("RATE_LIMIT_STREAK_RESET_SEC", 600.0)
# Use one batched quote call to pre-screen the universe instead of 1 candle call per symbol.
USE_BATCH_QUOTES: bool = _env_bool("USE_BATCH_QUOTES", True)
QUOTE_BATCH_SIZE: int = _env_int("QUOTE_BATCH_SIZE", 50)
MAX_CANDLE_CANDIDATES_PER_SCAN: int = _env_int("MAX_CANDLE_CANDIDATES_PER_SCAN", 12)
BROKER_REFRESH_INTERVAL_SEC: float = 180.0

# Candidates skipped because the candle quota was throttled are re-queued for the
# next bucket instead of being dropped.
CANDLE_DEFER_MAX: int = _env_int("CANDLE_DEFER_MAX", 100)
_candle_deferred: Deque[str] = deque(maxlen=max(10, CANDLE_DEFER_MAX))


class _ApiGate:
    """Space every SmartAPI call so a quote burst cannot collide with a candle call.

    Angel One counts rate limits across endpoints: a 50-token quote batch running
    at ~2 calls/sec was making the very next historical (candle) call land inside
    the throttle window, which then tripped a long global cooldown.
    """

    def __init__(self, min_gap_sec: float) -> None:
        self.min_gap_sec = max(0.0, min_gap_sec)
        self._last_call = 0.0
        self._lock = threading.Lock()

    def wait(self, min_gap_sec: Optional[float] = None) -> None:
        gap = self.min_gap_sec if min_gap_sec is None else max(0.0, min_gap_sec)
        if gap <= 0:
            return
        with self._lock:
            now = time.monotonic()
            remaining = gap - (now - self._last_call)
            if remaining > 0:
                time.sleep(remaining)
            self._last_call = time.monotonic()


_api_gate = _ApiGate(_env_float("API_GLOBAL_MIN_GAP_SEC", 0.75))
# Extra gap before a historical call when a quote batch may have just run.
CANDLE_QUOTE_GAP_SEC: float = _env_float("CANDLE_QUOTE_GAP_SEC", 1.5)
# A cooldown this short is waited out inline instead of losing the whole bucket.
CANDLE_INLINE_WAIT_MAX_SEC: float = _env_float("CANDLE_INLINE_WAIT_MAX_SEC", 15.0)

MAX_LLM_CALLS_PER_DAY: int = 20
MIN_LLM_INTERVAL_SEC: float = 30.0
LLM_COOLDOWN_SEC: float = 300.0

DASHBOARD_HOST: str = "127.0.0.1"
DASHBOARD_PORT: int = 8765
KEEP_DASHBOARD_AFTER_CLOSE: bool = True

# --- Email reporting (optional; does not affect trading logic) ---
EMAIL_REPORTING_ENABLED: bool = _env_bool("EMAIL_REPORTING_ENABLED", False)
EMAIL_SMTP_HOST: str = os.getenv("EMAIL_SMTP_HOST", "smtp.gmail.com").strip()
EMAIL_SMTP_PORT: int = _env_int("EMAIL_SMTP_PORT", 587)
EMAIL_SMTP_USER: str = os.getenv("EMAIL_SMTP_USER", "").strip()
EMAIL_SMTP_APP_PASSWORD: str = os.getenv("EMAIL_SMTP_APP_PASSWORD", "").strip().replace(" ", "")
EMAIL_FROM: str = os.getenv("EMAIL_FROM", EMAIL_SMTP_USER).strip()
EMAIL_TO: str = os.getenv("EMAIL_TO", EMAIL_SMTP_USER).strip()
EMAIL_REPORT_INTERVAL_MIN: int = max(1, _env_int("EMAIL_REPORT_INTERVAL_MIN", 30))
EMAIL_DAILY_SUMMARY_TIME: str = os.getenv("EMAIL_DAILY_SUMMARY_TIME", "15:30").strip()
EMAIL_SEND_ON_ENTRY: bool = _env_bool("EMAIL_SEND_ON_ENTRY", True)
EMAIL_SEND_ON_EXIT: bool = _env_bool("EMAIL_SEND_ON_EXIT", True)
EMAIL_SEND_PERIODIC: bool = _env_bool("EMAIL_SEND_PERIODIC", True)
EMAIL_SEND_DAILY_SUMMARY: bool = _env_bool("EMAIL_SEND_DAILY_SUMMARY", True)
EMAIL_TIMEOUT_SEC: float = _env_float("EMAIL_TIMEOUT_SEC", 20.0)
EMAIL_SUBJECT_PREFIX: str = os.getenv("EMAIL_SUBJECT_PREFIX", "[AngelOne MIS]").strip()

# --- Index-scaling daily workflow -----------------------------------------
# Pre-open: rank NSE sector/broad indices, keep the top N, and turn their
# unique constituents into the day's candidate list. Then run 5m entries and
# 10m monitoring with incremental on-disk candle caches.
INDEX_WORKFLOW_TOP_N: int = max(1, _env_int("INDEX_WORKFLOW_TOP_N", 3))
INDEX_WORKFLOW_PREOPEN_CACHE_DIR: Path = Path(
    os.getenv("INDEX_WORKFLOW_PREOPEN_CACHE_DIR", str(BASE_DIR / "cache"))
)
INDEX_WORKFLOW_OUTPUT_DIR: Path = Path(
    os.getenv("INDEX_WORKFLOW_OUTPUT_DIR", str(BASE_DIR / "output"))
)
INDEX_WORKFLOW_EMAIL_TO: str = os.getenv(
    "INDEX_WORKFLOW_EMAIL_TO", "vinothraja@outlook.com"
).strip()
# Entry cutoff: no new workflow entries after this IST time.
INDEX_WORKFLOW_ENTRY_CUTOFF: dt_time = dt_time(14, 45)
# Hourly momentum feeder window (first run at 10:15, last at 14:15).
INDEX_WORKFLOW_HOURLY_START: dt_time = dt_time(10, 15)
INDEX_WORKFLOW_HOURLY_END: dt_time = dt_time(14, 15)
INDEX_WORKFLOW_HOURLY_INTERVAL_SEC: int = max(
    60, _env_int("INDEX_WORKFLOW_HOURLY_INTERVAL_SEC", 3600)
)
INDEX_WORKFLOW_POLL_SEC: float = _env_float("INDEX_WORKFLOW_POLL_SEC", 15.0)
# Cap the candidate list so a broad index (e.g. NIFTY 500) cannot flood the
# candle quota. 0 disables the cap.
INDEX_WORKFLOW_MAX_STOCKS: int = max(0, _env_int("INDEX_WORKFLOW_MAX_STOCKS", 120))
# Workflow candidate price band (₹). Constituents outside the band are not
# monitored. Set either side to 0 to disable that side of the band.
INDEX_WORKFLOW_MIN_PRICE: float = _env_float("INDEX_WORKFLOW_MIN_PRICE", 100.0)
INDEX_WORKFLOW_MAX_PRICE: float = _env_float("INDEX_WORKFLOW_MAX_PRICE", 1500.0)
# If a constituent has no price in the pre-open row or NSE constituent payload,
# look it up on the NSE equity quote endpoint so the price band still applies.
INDEX_WORKFLOW_FETCH_MISSING_QUOTES: bool = _env_bool(
    "INDEX_WORKFLOW_FETCH_MISSING_QUOTES", True
)
INDEX_WORKFLOW_5M_MIN_BARS: int = _env_int("INDEX_WORKFLOW_5M_MIN_BARS", 7)
INDEX_WORKFLOW_10M_MIN_BARS: int = _env_int("INDEX_WORKFLOW_10M_MIN_BARS", 4)
# Early-session fallback: while the 5m series is still warming up, evaluate the
# same entry gates on 3m candles (first usable check ~09:36 instead of 09:50).
# If the 3m series is also incomplete, the cycle simply waits.
INDEX_WORKFLOW_EARLY_3M: bool = _env_bool("INDEX_WORKFLOW_EARLY_3M", True)
INDEX_WORKFLOW_3M_MIN_BARS: int = _env_int("INDEX_WORKFLOW_3M_MIN_BARS", 7)
# 3m scan window (user-configured): use 3m candles between 09:15 and 09:40.
INDEX_WORKFLOW_3M_WINDOW_START: dt_time = dt_time(9, 15)
INDEX_WORKFLOW_3M_WINDOW_END: dt_time = dt_time(9, 40)
# 5m evaluation starts at 09:50 (after 7 completed 5m bars from 09:15).
INDEX_WORKFLOW_5M_EVAL_START: dt_time = dt_time(9, 50)
INDEX_WORKFLOW_5M_LOOKBACK: int = _env_int("INDEX_WORKFLOW_5M_LOOKBACK", 6)
INDEX_WORKFLOW_10M_LOOKBACK: int = _env_int("INDEX_WORKFLOW_10M_LOOKBACK", 5)
# 10m momentum rule: require price above VWAP and a positive short-term slope.
INDEX_WORKFLOW_10M_MIN_RSI: float = _env_float("INDEX_WORKFLOW_10M_MIN_RSI", 50.0)

# Universe selection (direct market data; pre-open list disabled by default)
USE_NSE_PREOPEN: bool = _env_bool("USE_NSE_PREOPEN", False)  # legacy NSE pre-open API
NSE_PREOPEN_REQUIRE_TODAY: bool = _env_bool("NSE_PREOPEN_REQUIRE_TODAY", True)
NSE_PREOPEN_WAIT_MAX_SEC: int = _env_int("NSE_PREOPEN_WAIT_MAX_SEC", 1800)
# NSE pre-open order collection closes at 09:08 IST; wait until then before using pre-open data.
NSE_PREOPEN_COLLECTION_CLOSE: dt_time = dt_time(
    _env_int("NSE_PREOPEN_COLLECTION_CLOSE_HOUR", 9),
    _env_int("NSE_PREOPEN_COLLECTION_CLOSE_MIN", 8),
)
USE_DIRECT_MARKET_DATA: bool = _env_bool("USE_DIRECT_MARKET_DATA", True)
PREOPEN_MIN_PRICE: float = 100.0
PREOPEN_MAX_PRICE: float = 1500.0
PREOPEN_MIN_VOLUME: int = _env_int("PREOPEN_MIN_VOLUME", 50000)
PREOPEN_TOP_STOCKS: int = 30
REFRESH_UNIVERSE_HOURLY: bool = True  # Refresh stock list every hour

# Dynamic universe configuration (candidate selection != entry signal)
MAX_UNIVERSE_SIZE: int = _env_int("MAX_UNIVERSE_SIZE", 60)
MIN_PRICE: float = _env_float("MIN_PRICE", 50.0)
MAX_PRICE: float = _env_float("MAX_PRICE", 2500.0)
MIN_VOLUME: int = _env_int("MIN_VOLUME", 100000)
MIN_TURNOVER: float = _env_float("MIN_TURNOVER", 1_00_00_000.0)  # INR traded value (1 crore)
MIN_RELATIVE_VOLUME: float = _env_float("MIN_RELATIVE_VOLUME", 0.0)  # 0 disables
MAX_SPREAD_PCT: float = _env_float("MAX_SPREAD_PCT", 0.35)
UNIVERSE_QUOTE_BATCH_SIZE: int = _env_int("UNIVERSE_QUOTE_BATCH_SIZE", 50)
UNIVERSE_MAX_INSTRUMENTS_SCAN: int = _env_int("UNIVERSE_MAX_INSTRUMENTS_SCAN", 3000)

# Candidate ranking weights (sum = 100). This is universe selection only; entry
# signals still run the full RSI/MACD/VWAP/breakout gates separately.
UNIVERSE_W_REL_VOLUME: float = _env_float("UNIVERSE_W_REL_VOLUME", 20.0)
UNIVERSE_W_MOMENTUM: float = _env_float("UNIVERSE_W_MOMENTUM", 20.0)
UNIVERSE_W_VWAP: float = _env_float("UNIVERSE_W_VWAP", 15.0)
UNIVERSE_W_RSI: float = _env_float("UNIVERSE_W_RSI", 15.0)
UNIVERSE_W_MACD: float = _env_float("UNIVERSE_W_MACD", 10.0)
UNIVERSE_W_BREAKOUT: float = _env_float("UNIVERSE_W_BREAKOUT", 10.0)
UNIVERSE_W_SECTOR: float = _env_float("UNIVERSE_W_SECTOR", 10.0)

# Offline historical replay universe. When present, this cache is used with
# only previous-session bars, so past-date selection has no look-ahead.
UNIVERSE_CACHE_PATH: Path = Path(
    os.getenv(
        "MIS_UNIVERSE_CACHE",
        str(
            Path(os.getenv("MIS_GRID_TMP", "/data/data/com.termux/files/usr/tmp/opencode"))
            / "mis_candle_cache.json"
        ),
    )
)
UNIVERSE_ALLOW_LIVE_QUOTES_FOR_PAST: bool = _env_bool(
    "UNIVERSE_ALLOW_LIVE_QUOTES_FOR_PAST", False
)
UNIVERSE_LOG_TOP_N: int = _env_int("UNIVERSE_LOG_TOP_N", 10)

# Angel One API Configuration for Hourly Refresh
USE_ANGEL_FOR_HOURLY_REFRESH: bool = True  # Use Angel One API for hourly real-time volume updates

# High-activity (momentum) universe. Live discovery ranks the whole NSE equity
# pool by Angel One SmartAPI turnover; Moneycontrol market-stats pages are the
# fallback when the broker API is unavailable.
# When BYPASS_SECTOR_FILTER_FOR_ACTIVE_STOCKS is on these stocks skip only the
# sector-move gate; every other rule (bullish candle, breakout, volume, RSI,
# MACD, VWAP, gap) still applies.
USE_MONEYCONTROL_ACTIVITY: bool = _env_bool("USE_MONEYCONTROL_ACTIVITY", True)
USE_ACTIVITY_UNIVERSE: bool = _env_bool(
    "USE_ACTIVITY_UNIVERSE", USE_MONEYCONTROL_ACTIVITY
)
# Backtests normally exclude the live activity/movers overlay because it is a
# live feed. Set SIM_INCLUDE_ACTIVITY=true to replay the current overlay too.
SIM_INCLUDE_ACTIVITY: bool = _env_bool("SIM_INCLUDE_ACTIVITY", False)
# "angel" = live SmartAPI turnover scan, "moneycontrol" = website list,
# "both" = live first then website fallback.
LIVE_ACTIVITY_SOURCE: str = os.getenv("LIVE_ACTIVITY_SOURCE", "angel").strip().lower()
LIVE_ACTIVITY_TOP_STOCKS: int = _env_int("LIVE_ACTIVITY_TOP_STOCKS", 15)
LIVE_ACTIVITY_MIN_TURNOVER_INR: float = _env_float(
    "LIVE_ACTIVITY_MIN_TURNOVER_INR", 1_00_00_000.0
)
LIVE_ACTIVITY_REFRESH_SEC: float = _env_float("LIVE_ACTIVITY_REFRESH_SEC", 900.0)
LIVE_ACTIVITY_MAX_POOL: int = _env_int("LIVE_ACTIVITY_MAX_POOL", 2800)
LIVE_ACTIVITY_BATCH_SLEEP_SEC: float = _env_float(
    "LIVE_ACTIVITY_BATCH_SLEEP_SEC", 0.15
)
MONEYCONTROL_ACTIVITY_SLUGS: Tuple[str, ...] = _env_list(
    "MONEYCONTROL_ACTIVITY_SLUGS",
    (
        "volume-shockers-nse",     # unusual volume vs 1-month average
        "most-active-stocks-nse",  # highest traded value / turnover
    ),
)
MONEYCONTROL_TOP_STOCKS: int = _env_int("MONEYCONTROL_TOP_STOCKS", 15)
MONEYCONTROL_TIMEOUT_SEC: float = _env_float("MONEYCONTROL_TIMEOUT_SEC", 20.0)
# Also pull NSE live gainers/losers (the same list shown on NSE "Top Gainers/Losers").
# This catches movers that pre-open/activity scans miss.
USE_NSE_MOVERS_UNIVERSE: bool = _env_bool("USE_NSE_MOVERS_UNIVERSE", True)
NSE_MOVERS_TOP_STOCKS: int = _env_int("NSE_MOVERS_TOP_STOCKS", 20)
NSE_MOVERS_SOURCES: Tuple[str, ...] = _env_list(
    "NSE_MOVERS_SOURCES", ("allSec", "FOSec")
)
BYPASS_SECTOR_FILTER_FOR_ACTIVE_STOCKS: bool = _env_bool(
    "BYPASS_SECTOR_FILTER_FOR_ACTIVE_STOCKS", True
)
ACTIVITY_SECTOR: str = "MOMENTUM"

STOCK_SECTOR_MAP: Dict[str, str] = {
    "HDFCBANK-EQ": "NIFTY BANK",
    "PNB-EQ": "NIFTY BANK",
    "INFY-EQ": "NIFTY IT",
    "HCLTECH-EQ": "NIFTY IT",
    "JSWSTEEL-EQ": "NIFTY METAL",
    "VEDL-EQ": "NIFTY METAL",
    "JINDALSTEL-EQ": "NIFTY METAL",
    "TATASTEEL-EQ": "NIFTY METAL",
    "ADANIPOWER-EQ": "NIFTY ENERGY",
    "ONGC-EQ": "NIFTY ENERGY",
    "IOC-EQ": "NIFTY ENERGY",
    "SUZLON-EQ": "NIFTY ENERGY",
    "CIPLA-EQ": "NIFTY PHARMA",
    "AUROPHARMA-EQ": "NIFTY PHARMA",
    "BHARATFORG-EQ": "NIFTY AUTO",
    "TATAMOTORS-EQ": "NIFTY AUTO",
    "ITC-EQ": "NIFTY FMCG",
    "ADANIPORTS-EQ": "NIFTY 100",
    "JIOFIN-EQ": "NIFTY 100",
    "DLF-EQ": "NIFTY REALTY",
    "HUBTOWN-EQ": "NIFTY REALTY",
    "NBCC-EQ": "NIFTY REALTY",
    "HEG-EQ": "NIFTY 500",
    "GRAPHITE-EQ": "NIFTY 500",
    "HAL-EQ": "NIFTY 500",
    "HUDCO-EQ": "NIFTY PSE",
    "IRFC-EQ": "NIFTY PSE",
    "BEL-EQ": "NIFTY PSE",
    "RECLTD-EQ": "NIFTY PSE",
    "RVNL-EQ": "NIFTY INFRA",
}

# Verified NSE index tokens from master_mapping_default.csv
INDEX_TOKEN_MAP: Dict[str, Tuple[str, str]] = {
    "NIFTY 50": ("NSE", "99926000"),
    "NIFTY 100": ("NSE", "99926012"),
    "NIFTY 500": ("NSE", "99926004"),
    "NIFTY BANK": ("NSE", "99926009"),
    "NIFTY IT": ("NSE", "99926008"),
    "NIFTY METAL": ("NSE", "99926030"),
    "NIFTY ENERGY": ("NSE", "99926020"),
    "NIFTY PHARMA": ("NSE", "99926023"),
    "NIFTY AUTO": ("NSE", "99926029"),
    "NIFTY FMCG": ("NSE", "99926021"),
    "NIFTY REALTY": ("NSE", "99926018"),
    "NIFTY INFRA": ("NSE", "99926019"),
    "NIFTY PSE": ("NSE", "99926024"),
}

# Fallback NSE -EQ tokens if master mapping CSV is unavailable
FALLBACK_STOCK_TOKENS: Dict[str, Tuple[str, str]] = {
    "HEGAM-EQ": ("NSE", "15138"),
    "HEG-EQ": ("NSE", "15138"),
    "GRAPHITE-EQ": ("NSE", "5269"),
    "MAGACOAL-EQ": ("NSE", "5329"),
}

# Normalised symbol -> exact NSE tradingsymbol from the scrip master
# (for example TRITURBINE -> TRITURBINE-EQ). Used only for order placement.
ORDER_SYMBOLS: Dict[str, str] = {}


class ReinforcementLearner:
    """Simple Thompson Sampling for parameter optimization (Multi-Armed Bandit)."""
    
    def __init__(self, logger: Optional[logging.Logger] = None):
        self.logger = logger
        self.reset()
        
    def reset(self):
        """Reset learning state."""
        # Track parameter combinations and their performance
        # Format: {param_combo: {'wins': 0, 'losses': 0, 'total_pnl': 0.0}}
        self.param_history: Dict[str, Dict[str, Any]] = {}
        
        # Current active parameters
        self.current_params = {
            'MIN_RSI': MIN_RSI,
            'MAX_RSI': MAX_RSI,
            'MIN_VOLUME_RATIO': MIN_VOLUME_RATIO,
            'MAX_GAP_PCT': MAX_GAP_PCT,
            'MAX_TOP_WICK_RATIO': MAX_TOP_WICK_RATIO,
        }
        
        # Recent trade outcomes for reward calculation
        self.recent_trades: List[Dict[str, Any]] = []
        
    def get_param_key(self, params: Dict[str, float]) -> str:
        """Generate a key for parameter combination."""
        return f"R{params['MIN_RSI']}-{params['MAX_RSI']}_V{params['MIN_VOLUME_RATIO']}_G{params['MAX_GAP_PCT']}_W{params['MAX_TOP_WICK_RATIO']}"
    
    def select_parameters(self) -> Dict[str, float]:
        """Select parameters using Thompson Sampling (explore-exploit)."""
        if not ENABLE_RL or not HAS_NUMPY:
            return self.current_params.copy()
        
        # Generate parameter variations
        param_variations = self._generate_variations()
        
        # Thompson Sampling: select based on posterior distribution
        best_params = self.current_params.copy()
        best_score = -float('inf')
        
        for params in param_variations:
            key = self.get_param_key(params)
            
            if key not in self.param_history:
                # New parameter combo - explore
                if random.random() < RL_EXPLORATION_RATE:
                    return params
                continue
            
            # Calculate Thompson Sampling score
            history = self.param_history[key]
            wins = history['wins'] + 1  # Beta prior
            losses = history['losses'] + 1  # Beta prior
            
            # Sample from Beta distribution
            score = np.random.beta(wins, losses) if HAS_NUMPY else random.random()
            
            if score > best_score:
                best_score = score
                best_params = params
        
        # Occasionally explore
        if random.random() < RL_EXPLORATION_RATE:
            return random.choice(param_variations)
        
        return best_params
    
    def _generate_variations(self) -> List[Dict[str, float]]:
        """Generate parameter variations around current values."""
        variations = []
        
        # Base variations
        rsi_variations = [
            (MIN_RSI, MAX_RSI),
            (MIN_RSI - 5, MAX_RSI + 5),
            (MIN_RSI + 5, MAX_RSI - 5),
            (45, 75),
            (40, 70),
        ]
        
        volume_variations = [MIN_VOLUME_RATIO, MIN_VOLUME_RATIO - 0.2, MIN_VOLUME_RATIO + 0.2, 1.0, 1.4]
        gap_variations = [MAX_GAP_PCT, MAX_GAP_PCT + 0.5, MAX_GAP_PCT - 0.5, 3.0, 2.0]
        wick_variations = [MAX_TOP_WICK_RATIO, MAX_TOP_WICK_RATIO + 0.05, MAX_TOP_WICK_RATIO - 0.05, 0.35, 0.25]
        
        # Generate combinations
        for rsi_min, rsi_max in rsi_variations:
            for vol in volume_variations:
                for gap in gap_variations:
                    for wick in wick_variations:
                        variations.append({
                            'MIN_RSI': max(30, min(70, rsi_min)),
                            'MAX_RSI': max(50, min(80, rsi_max)),
                            'MIN_VOLUME_RATIO': max(0.8, min(2.0, vol)),
                            'MAX_GAP_PCT': max(1.5, min(4.0, gap)),
                            'MAX_TOP_WICK_RATIO': max(0.2, min(0.5, wick)),
                        })
        
        return variations
    
    def record_trade(self, pnl: float, params: Dict[str, float]):
        """Record trade outcome for learning."""
        if not ENABLE_RL:
            return
        
        key = self.get_param_key(params)
        
        if key not in self.param_history:
            self.param_history[key] = {'wins': 0, 'losses': 0, 'total_pnl': 0.0, 'trades': 0}
        
        self.param_history[key]['trades'] += 1
        self.param_history[key]['total_pnl'] += pnl
        
        if pnl > 0:
            self.param_history[key]['wins'] += 1
        else:
            self.param_history[key]['losses'] += 1
        
        # Track recent trades
        self.recent_trades.append({'pnl': pnl, 'params': params.copy()})
        if len(self.recent_trades) > RL_REWARD_WINDOW:
            self.recent_trades.pop(0)
        
        if self.logger:
            win_rate = self.param_history[key]['wins'] / self.param_history[key]['trades']
            avg_pnl = self.param_history[key]['total_pnl'] / self.param_history[key]['trades']
            self.logger.info(
                f"RL: {key} | Trades: {self.param_history[key]['trades']} | "
                f"Win Rate: {win_rate:.1%} | Avg P&L: Rs.{avg_pnl:.2f}"
            )
    
    def get_best_parameters(self) -> Dict[str, float]:
        """Return best performing parameters based on history."""
        if not self.param_history:
            return self.current_params.copy()
        
        best_key = None
        best_score = -float('inf')
        
        for key, history in self.param_history.items():
            if history['trades'] < 5:  # Need minimum samples
                continue
            
            # Score = win_rate * avg_pnl (risk-adjusted)
            win_rate = history['wins'] / history['trades']
            avg_pnl = history['total_pnl'] / history['trades']
            score = win_rate * avg_pnl
            
            if score > best_score:
                best_score = score
                best_key = key
        
        if best_key:
            # Parse key back to parameters
            parts = best_key.split('_')
            rsi_parts = parts[0].replace('R', '').split('-')
            vol = float(parts[1].replace('V', ''))
            gap = float(parts[2].replace('G', ''))
            wick = float(parts[3].replace('W', ''))
            
            return {
                'MIN_RSI': float(rsi_parts[0]),
                'MAX_RSI': float(rsi_parts[1]),
                'MIN_VOLUME_RATIO': vol,
                'MAX_GAP_PCT': gap,
                'MAX_TOP_WICK_RATIO': wick,
            }
        
        return self.current_params.copy()
    
    def save_state(self, path: Path):
        """Save learning state to file."""
        try:
            state = {
                'param_history': self.param_history,
                'current_params': self.current_params,
            }
            path.write_text(json.dumps(state, indent=2))
            if self.logger:
                self.logger.info(f"RL state saved to {path}")
        except Exception as exc:
            if self.logger:
                self.logger.error(f"Failed to save RL state: {exc}")
    
    def load_state(self, path: Path):
        """Load learning state from file."""
        try:
            if path.exists():
                state = json.loads(path.read_text())
                self.param_history = state.get('param_history', {})
                self.current_params = state.get('current_params', self.current_params)
                if self.logger:
                    self.logger.info(f"RL state loaded from {path}")
        except Exception as exc:
            if self.logger:
                self.logger.error(f"Failed to load RL state: {exc}")


class MemoryLogHandler(logging.Handler):
    """Keeps recent log lines in memory for the browser dashboard."""

    def __init__(self, max_lines: int = 200) -> None:
        super().__init__()
        self._lines: Deque[str] = deque(maxlen=max_lines)
        self._lock = threading.Lock()

    def emit(self, record: logging.LogRecord) -> None:
        msg = self.format(record)
        with self._lock:
            self._lines.append(msg)

    def tail(self, limit: int = 80) -> List[str]:
        with self._lock:
            items = list(self._lines)
        return items[-limit:]


MEMORY_LOG_HANDLER = MemoryLogHandler(max_lines=250)


def setup_daily_logger(name: str = "mis_trade") -> Tuple[logging.Logger, Path]:
    """Write logs to ~/logs/mis_trade_YYYY-MM-DD.log, stdout, and memory ring buffer."""
    LOG_DIR.mkdir(parents=True, exist_ok=True)
    today_str = datetime.now(IST).strftime("%Y-%m-%d")
    log_path = LOG_DIR / f"mis_trade_{today_str}.log"

    logger = logging.getLogger(name)
    logger.setLevel(logging.INFO)
    logger.handlers.clear()
    logger.propagate = False

    fmt = logging.Formatter(
        fmt="%(asctime)s [%(levelname)s] %(message)s",
        datefmt="%Y-%m-%d %H:%M:%S",
    )

    file_handler = logging.FileHandler(log_path, encoding="utf-8")
    file_handler.setFormatter(fmt)

    stream_handler = logging.StreamHandler()
    stream_handler.setFormatter(fmt)

    MEMORY_LOG_HANDLER.setFormatter(fmt)

    logger.addHandler(file_handler)
    logger.addHandler(stream_handler)
    logger.addHandler(MEMORY_LOG_HANDLER)
    return logger, log_path


def _normalise_symbol(symbol: Any) -> str:
    """Normalise NSE symbols so MARSONS and MARSONS-EQ resolve to one key."""
    text = str(symbol or "").strip().upper()
    for suffix in ("-EQ", "-BE", "-BZ", "-BL"):
        if text.endswith(suffix):
            return text[: -len(suffix)]
    return text


def get_order_symbol(symbol: Any) -> str:
    """Return the exact NSE tradingsymbol for SmartAPI orders (e.g. TATASTEEL-EQ)."""
    raw = str(symbol or "").strip().upper()
    if not raw:
        return raw
    return ORDER_SYMBOLS.get(_normalise_symbol(raw), raw)


def load_symbol_tokens(
    symbols: List[str],
    logger: Optional[logging.Logger] = None,
) -> Dict[str, Tuple[str, str]]:
    """Resolve NSE trading symbols to (exchange, token).

    Source order: Angel scrip master JSON (newest, includes small caps), then
    the bundled master CSV, then the small hardcoded fallback. Scans are not
    stopped early, because the old early-break silently dropped symbols.
    """
    wanted = {_normalise_symbol(s) for s in symbols if str(s or "").strip()}
    resolved: Dict[str, Tuple[str, str]] = {}

    def add(symbol: Any, exchange: Any, token: Any) -> None:
        base = _normalise_symbol(symbol)
        clean_token = str(token or "").strip()
        if base in wanted and clean_token and base not in resolved:
            resolved[base] = (str(exchange).strip().upper(), clean_token)
            if str(exchange).strip().upper() == "NSE":
                ORDER_SYMBOLS.setdefault(base, str(symbol).strip().upper())

    # 1) Angel scrip master JSON (most complete; NSE rows only)
    json_path = next((p for p in MASTER_JSON_CANDIDATES if p.exists()), None)
    if json_path is not None:
        try:
            data = json.loads(json_path.read_text(encoding="utf-8"))
            rows = data.get("rows", data) if isinstance(data, dict) else data
            for row in rows or []:
                if not isinstance(row, dict):
                    continue
                if str(row.get("exch_seg") or "").strip().upper() != "NSE":
                    continue
                add(row.get("symbol"), "NSE", row.get("token"))
            if logger:
                cache_date = data.get("date") if isinstance(data, dict) else None
                logger.info(
                    f"Resolved {len(resolved)}/{len(wanted)} tokens from {json_path.name}"
                    + (f" (cache date {cache_date})" if cache_date else "")
                )
        except Exception as exc:
            if logger:
                logger.warning(f"Failed to read {json_path}: {exc}")

    # 2) Bundled CSV fallback for anything still missing
    if len(resolved) < len(wanted):
        csv_path = next((p for p in MASTER_CSV_CANDIDATES if p.exists()), None)
        if csv_path is not None:
            try:
                with csv_path.open("r", encoding="utf-8", newline="") as f:
                    for row in csv.DictReader(f):
                        if str(row.get("exch_seg") or "").strip().upper() != "NSE":
                            continue
                        add(row.get("symbol"), "NSE", row.get("token"))
                if logger:
                    logger.info(
                        f"Resolved {len(resolved)}/{len(wanted)} tokens after CSV fallback "
                        f"({csv_path.name})"
                    )
            except Exception as exc:
                if logger:
                    logger.warning(f"Failed to read {csv_path}: {exc}")
        elif logger:
            logger.warning("Master mapping CSV not found; token resolution may be incomplete.")

    # 3) Hardcoded fallback for the last few symbols
    for fallback_symbol, exch_tok in FALLBACK_STOCK_TOKENS.items():
        if len(resolved) >= len(wanted):
            break
        add(fallback_symbol, exch_tok[0], exch_tok[1])

    missing = sorted(wanted - set(resolved))
    if logger:
        logger.info(
            f"Resolved {len(resolved)}/{len(wanted)} stock tokens"
            + (f" (missing={missing})" if missing else " (all symbols resolved)")
        )

    # Alias the exact spellings that were requested (e.g. GRAPHITE-EQ) so
    # callers can keep using either the raw or normalised symbol.
    for raw in symbols:
        raw_text = str(raw or "").strip()
        if not raw_text or raw_text in resolved:
            continue
        key = _normalise_symbol(raw_text)
        if key in resolved:
            resolved[raw_text] = resolved[key]
    return resolved


def estimate_mis_charges(entry_price: float, exit_price: float, qty: int) -> float:
    """Estimate Indian NSE equity intraday (MIS) round-trip charges in INR."""
    if qty <= 0 or entry_price <= 0 or exit_price <= 0:
        return 0.0
    buy_val = entry_price * qty
    sell_val = exit_price * qty
    turnover = buy_val + sell_val

    buy_brok = min(20.0, buy_val * 0.0003)
    sell_brok = min(20.0, sell_val * 0.0003)
    brokerage = buy_brok + sell_brok
    stt = sell_val * 0.00025
    exch_txn = turnover * 0.0000307
    sebi = turnover * 0.000001
    stamp = buy_val * 0.00003
    gst = 0.18 * (brokerage + exch_txn + sebi)
    return round(brokerage + stt + exch_txn + sebi + stamp + gst, 2)


class DailyTradeState:
    """Persists multi-trade intraday state, open positions, and detailed exit summaries."""

    def __init__(
        self,
        state_dir: Path = LOG_DIR,
        date_str: Optional[str] = None,
        state_filename: Optional[str] = None,
        write_journal: bool = True,
        load_existing: bool = True,
    ) -> None:
        self.state_dir = state_dir
        self.state_dir.mkdir(parents=True, exist_ok=True)
        self.date_str = date_str or datetime.now(IST).strftime("%Y-%m-%d")
        self.path = self.state_dir / (state_filename or f"trade_state_{self.date_str}.json")
        self.journal_path = self.state_dir / "trade_journal.jsonl"
        self.write_journal = write_journal
        self.lock = threading.RLock()
        self.data = self._load() if load_existing else self._default()

    def _default(self) -> Dict[str, Any]:
        return {
            "date": self.date_str,
            "next_trade_seq": 1,
            "open_positions": {},
            "closed_trades": [],
            "last_exit_epoch": {},
            "gross_pnl": 0.0,
            "estimated_charges": 0.0,
            "net_pnl": 0.0,
        }

    def _load(self) -> Dict[str, Any]:
        if self.path.exists():
            try:
                loaded = json.loads(self.path.read_text(encoding="utf-8"))
                if loaded.get("date") == self.date_str:
                    merged = {**self._default(), **loaded}
                    # Migrate legacy single-position state if present
                    legacy_pos = loaded.get("active_position")
                    if legacy_pos and not merged.get("open_positions"):
                        sym = legacy_pos.get("symbol")
                        if sym:
                            merged["open_positions"][sym] = {
                                "trade_id": f"T{merged['next_trade_seq']:03d}",
                                "symbol": sym,
                                "qty": int(legacy_pos.get("qty", 0)),
                                "entry_price": float(legacy_pos.get("entry_price", 0.0)),
                                "ltp": float(legacy_pos.get("entry_price", 0.0)),
                                "entry_time": datetime.now(IST).strftime("%H:%M:%S"),
                                "status": "OPEN",
                            }
                            merged["next_trade_seq"] += 1
                    return merged
            except Exception:
                pass
        return self._default()

    def save(self) -> None:
        with self.lock:
            self._recompute_totals()
            tmp_path = self.path.with_suffix(".tmp")
            tmp_path.write_text(json.dumps(self.data, indent=2), encoding="utf-8")
            os.replace(tmp_path, self.path)

    def _recompute_totals(self) -> None:
        closed = self.data.get("closed_trades", [])
        gross = sum(float(t.get("gross_pnl", 0.0)) for t in closed)
        charges = sum(float(t.get("estimated_charges", 0.0)) for t in closed)
        net = sum(float(t.get("net_pnl", 0.0)) for t in closed)
        self.data["gross_pnl"] = round(gross, 2)
        self.data["estimated_charges"] = round(charges, 2)
        self.data["net_pnl"] = round(net, 2)

    @property
    def trade_taken(self) -> bool:
        """Kept for backwards compatibility; returns True if at least one trade occurred."""
        with self.lock:
            return bool(self.data.get("closed_trades") or self.data.get("open_positions"))

    @property
    def total_trades_today(self) -> int:
        with self.lock:
            return len(self.data.get("closed_trades", [])) + len(
                self.data.get("open_positions", {})
            )

    def open_positions_snapshot(self) -> List[Dict[str, Any]]:
        with self.lock:
            return [dict(pos) for pos in self.data.get("open_positions", {}).values()]

    def closed_trades_snapshot(self) -> List[Dict[str, Any]]:
        with self.lock:
            return [dict(t) for t in self.data.get("closed_trades", [])]

    def committed_margin(self, leverage: float = LEVERAGE) -> float:
        with self.lock:
            total_exposure = sum(
                float(p.get("entry_price", 0.0)) * int(p.get("qty", 0))
                for p in self.data.get("open_positions", {}).values()
            )
            return round(total_exposure / max(leverage, 1.0), 2)

    def can_open_symbol(
        self,
        symbol: str,
        max_trades_per_day: int = MAX_TRADES_PER_DAY,
        max_concurrent: int = MAX_CONCURRENT_POSITIONS,
        cooldown_sec: int = SYMBOL_REENTRY_COOLDOWN_SEC,
        now_ts: Optional[datetime] = None,
    ) -> Tuple[bool, str]:
        with self.lock:
            open_map = self.data.get("open_positions", {})
            if symbol in open_map:
                return False, "already_open"
            if max_concurrent > 0 and len(open_map) >= max_concurrent:
                return False, "max_concurrent_reached"
            if max_trades_per_day > 0 and self.total_trades_today >= max_trades_per_day:
                return False, "max_daily_trades_reached"
            last_exit = float(self.data.get("last_exit_epoch", {}).get(symbol, 0.0))
            cur_epoch = now_ts.timestamp() if now_ts is not None else time.time()
            if last_exit > 0 and (cur_epoch - last_exit) < cooldown_sec:
                return False, "symbol_cooldown"
            return True, "ok"

    def set_open_position(
        self,
        symbol: str,
        qty: int,
        entry_price: float,
        *,
        token: str = "",
        exchange: str = "NSE",
        sector: str = "",
        target_price: float = 0.0,
        stop_loss: float = 0.0,
        entry_reason: str = "",
        order_id: str = "",
        dry_run: bool = True,
        metrics: Optional[Dict[str, Any]] = None,
        now_ts: Optional[datetime] = None,
    ) -> Dict[str, Any]:
        with self.lock:
            seq = int(self.data.get("next_trade_seq", 1))
            self.data["next_trade_seq"] = seq + 1
            trade_id = f"{self.date_str.replace('-', '')}-T{seq:03d}"
            now_ist = now_ts or datetime.now(IST)
            record: Dict[str, Any] = {
                "trade_id": trade_id,
                "date": self.date_str,
                "symbol": symbol,
                "token": token,
                "exchange": exchange,
                "sector": sector,
                "side": "BUY",
                "product": "INTRADAY",
                "mode": "DRY_RUN" if dry_run else "LIVE",
                "qty": int(qty),
                "entry_price": round(float(entry_price), 2),
                "ltp": round(float(entry_price), 2),
                "target_price": round(float(target_price), 2),
                "stop_loss": round(float(stop_loss), 2),
                "initial_stop_loss": round(float(stop_loss), 2),
                "breakeven_armed": False,
                "low_since_entry": round(float(entry_price), 2),
                "high_since_entry": round(float(entry_price), 2),
                "entry_time": now_ist.strftime("%H:%M:%S"),
                "entry_iso": now_ist.isoformat(timespec="seconds"),
                "entry_order_id": order_id or ("SIM-" + trade_id),
                "entry_reason": entry_reason,
                "metrics": metrics or {},
                "strategy": (metrics or {}).get("strategy", ""),
                "unrealized_pnl": 0.0,
                "unrealized_pnl_pct": 0.0,
                "last_updated": now_ist.strftime("%H:%M:%S"),
                "status": "OPEN",
            }
            self.data.setdefault("open_positions", {})[symbol] = record
            self.save()
            return dict(record)

    def update_open_ltp(
        self, symbol: str, ltp: float, high: Optional[float] = None
    ) -> Optional[Dict[str, Any]]:
        with self.lock:
            pos = self.data.get("open_positions", {}).get(symbol)
            if pos is None or ltp <= 0:
                return None
            entry_price = float(pos.get("entry_price", 0.0))
            qty = int(pos.get("qty", 0))
            unrealized = (ltp - entry_price) * qty
            pct = ((ltp - entry_price) / entry_price * 100.0) if entry_price > 0 else 0.0
            pos["ltp"] = round(ltp, 2)
            low_since_entry = float(pos.get("low_since_entry") or entry_price)
            if ltp < low_since_entry:
                pos["low_since_entry"] = round(ltp, 2)
            high_since_entry = float(pos.get("high_since_entry") or entry_price)
            observed_high = max(high or 0.0, ltp, high_since_entry)
            if observed_high > high_since_entry:
                pos["high_since_entry"] = round(observed_high, 2)
            pos["unrealized_pnl"] = round(unrealized, 2)
            pos["unrealized_pnl_pct"] = round(pct, 2)
            pos["last_updated"] = datetime.now(IST).strftime("%H:%M:%S")
            self.save()
            return dict(pos)

    def update_open_stop(
        self,
        symbol: str,
        stop_loss: float,
        *,
        breakeven_armed: Optional[bool] = None,
    ) -> Optional[Dict[str, Any]]:
        """Persist a new stop-loss for an open position (e.g. breakeven move)."""
        with self.lock:
            pos = self.data.get("open_positions", {}).get(symbol)
            if pos is None or stop_loss <= 0:
                return None
            pos["stop_loss"] = round(float(stop_loss), 2)
            if breakeven_armed is not None:
                pos["breakeven_armed"] = bool(breakeven_armed)
            pos["stop_updated"] = datetime.now(IST).strftime("%H:%M:%S")
            self.save()
            return dict(pos)

    def close_position(
        self,
        symbol: str,
        exit_price: float,
        *,
        exit_reason: str = "SQUAREOFF",
        exit_order_id: str = "",
        estimated_charges: Optional[float] = None,
        now_ts: Optional[datetime] = None,
    ) -> Optional[Dict[str, Any]]:
        with self.lock:
            pos = self.data.get("open_positions", {}).pop(symbol, None)
            if pos is None:
                return None

            qty = int(pos.get("qty") or 0)
            entry_price = float(pos.get("entry_price") or 0.0)
            exit_price = round(float(exit_price), 2)
            gross_pnl = round((exit_price - entry_price) * qty, 2)
            charges = (
                round(float(estimated_charges), 2)
                if estimated_charges is not None
                else estimate_mis_charges(entry_price, exit_price, qty)
            )
            net_pnl = round(gross_pnl - charges, 2)
            invested_exposure = entry_price * qty
            net_pnl_pct = round((net_pnl / invested_exposure * 100.0), 2) if invested_exposure > 0 else 0.0

            now_ist = now_ts or datetime.now(IST)
            holding_min = 0.0
            entry_iso = pos.get("entry_iso")
            if entry_iso:
                try:
                    t0 = datetime.fromisoformat(entry_iso)
                    holding_min = round(max((now_ist - t0).total_seconds(), 0.0) / 60.0, 1)
                except Exception:
                    pass

            closed_record = {
                **pos,
                "exit_price": exit_price,
                "exit_time": now_ist.strftime("%H:%M:%S"),
                "exit_iso": now_ist.isoformat(timespec="seconds"),
                "exit_order_id": exit_order_id or f"SIM-EXIT-{pos.get('trade_id', '')}",
                "exit_reason": exit_reason,
                "holding_minutes": holding_min,
                "gross_pnl": gross_pnl,
                "estimated_charges": charges,
                "net_pnl": net_pnl,
                "net_pnl_pct": net_pnl_pct,
                "status": "CLOSED",
            }
            self.data.setdefault("closed_trades", []).append(closed_record)
            self.data.setdefault("last_exit_epoch", {})[symbol] = (
                now_ist.timestamp() if now_ts is not None else time.time()
            )
            self.save()
            if self.write_journal:
                self._append_journal(closed_record)
            return dict(closed_record)

    def _append_journal(self, closed_record: Dict[str, Any]) -> None:
        try:
            with self.journal_path.open("a", encoding="utf-8") as f:
                f.write(json.dumps(closed_record) + "\n")
        except Exception:
            pass

    def recent_journal_entries(self, limit: int = 10) -> List[Dict[str, Any]]:
        if not self.journal_path.exists():
            return []
        try:
            lines = self.journal_path.read_text(encoding="utf-8").splitlines()[-limit:]
            return [json.loads(line) for line in lines if line.strip()]
        except Exception:
            return []

    def summary_stats(self) -> Dict[str, Any]:
        with self.lock:
            closed = self.data.get("closed_trades", [])
            open_list = list(self.data.get("open_positions", {}).values())
            wins = sum(1 for t in closed if float(t.get("net_pnl", 0.0)) > 0)
            losses = sum(1 for t in closed if float(t.get("net_pnl", 0.0)) < 0)
            breakeven = len(closed) - wins - losses
            unrealized = sum(float(p.get("unrealized_pnl", 0.0)) for p in open_list)
            self._recompute_totals()
            return {
                "date": self.date_str,
                "closed_count": len(closed),
                "open_count": len(open_list),
                "total_trades": len(closed) + len(open_list),
                "wins": wins,
                "losses": losses,
                "breakeven": breakeven,
                "gross_pnl": self.data["gross_pnl"],
                "estimated_charges": self.data["estimated_charges"],
                "net_pnl": self.data["net_pnl"],
                "unrealized_pnl": round(unrealized, 2),
                "committed_margin": self.committed_margin(),
            }


def log_trade_entry(logger: logging.Logger, trade: Dict[str, Any], ctx: Optional["RuntimeContext"] = None) -> None:
    logger.info(
        f"[ENTRY {trade['mode']}] {trade['trade_id']} | {trade['side']} {trade['symbol']} ({trade['sector']}) | "
        f"qty={trade['qty']} @ ₹{trade['entry_price']:.2f} | "
        f"target=₹{trade['target_price']:.2f} | sl=₹{trade['stop_loss']:.2f} | "
        f"order_id={trade['entry_order_id']} | reason={trade['entry_reason']}"
    )
    reporter = getattr(ctx, "email_reporter", None) if ctx is not None else None
    if reporter is not None:
        try:
            reporter.notify_trade_entry(trade)
        except Exception as exc:
            logger.warning(f"[EMAIL] entry notify failed: {type(exc).__name__}: {exc}")


def log_trade_exit(logger: logging.Logger, trade: Dict[str, Any], ctx: Optional["RuntimeContext"] = None) -> None:
    logger.info(
        f"[EXIT {trade['mode']}] {trade['trade_id']} | {trade['symbol']} | "
        f"qty={trade['qty']} | entry=₹{trade['entry_price']:.2f} ({trade['entry_time']}) -> "
        f"exit=₹{trade['exit_price']:.2f} ({trade['exit_time']}) | "
        f"reason={trade['exit_reason']} | held={trade['holding_minutes']:.1f}m | "
        f"gross=₹{trade['gross_pnl']:.2f} | charges=₹{trade['estimated_charges']:.2f} | "
        f"net=₹{trade['net_pnl']:.2f} ({trade['net_pnl_pct']:+.2f}%)"
    )
    reporter = getattr(ctx, "email_reporter", None) if ctx is not None else None
    if reporter is not None:
        try:
            reporter.notify_trade_exit(trade)
        except Exception as exc:
            logger.warning(f"[EMAIL] exit notify failed: {type(exc).__name__}: {exc}")



def _email_reporting_configured() -> bool:
    return bool(EMAIL_SMTP_USER and EMAIL_SMTP_APP_PASSWORD and EMAIL_TO)


def _parse_hhmm(value: str, default: dt_time) -> dt_time:
    try:
        parts = str(value).strip().split(":")
        return dt_time(int(parts[0]), int(parts[1]))
    except Exception:
        return default


def _fmt_inr(value: Any) -> str:
    try:
        return f"₹{float(value):,.2f}"
    except Exception:
        return "₹0.00"


def _html_escape(value: Any) -> str:
    return (
        str(value if value is not None else "")
        .replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace('"', "&quot;")
        .replace("'", "&#39;")
    )


def _strategy_name() -> str:
    if ORB_STRATEGY:
        return "ORB (Opening Range Breakout)"
    if IMPROVED_STRATEGY:
        return "IMPROVED"
    return "LEGACY"


def _market_status(now_ist: Optional[datetime] = None) -> str:
    now_ist = now_ist or datetime.now(IST)
    t = now_ist.time()
    wd = now_ist.weekday()  # Mon=0
    if wd >= 5:
        return "CLOSED (Weekend)"
    if t < PEAK_MORNING_START:
        return "CLOSED (Pre-market)"
    if t > MARKET_CLOSE:
        return "CLOSED (Post-market)"
    if t >= SQUAREOFF_TIME:
        return "OPEN (Square-off window)"
    if is_entry_allowed(t):
        return "OPEN (Entries allowed)"
    return "OPEN (Entries paused)"


def build_dashboard_report(payload: Dict[str, Any], report_title: str = "Trading Dashboard Report") -> Tuple[str, str, str]:
    """Build (subject, text, html) using the same payload as the web dashboard."""
    summary = payload.get("summary") or {}
    open_positions = payload.get("open_positions") or []
    closed_trades = payload.get("closed_trades") or []
    cfg = payload.get("config") or {}
    now_str = str(payload.get("server_time_ist") or datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S IST"))
    dry_run = bool(payload.get("dry_run"))
    phase = str(payload.get("phase") or "-")
    market = _market_status()
    strategy = _strategy_name()

    net = float(summary.get("net_pnl") or 0.0)
    gross = float(summary.get("gross_pnl") or 0.0)
    charges = float(summary.get("estimated_charges") or 0.0)
    unreal = float(summary.get("unrealized_pnl") or 0.0)
    wins = int(summary.get("wins") or 0)
    losses = int(summary.get("losses") or 0)
    open_count = int(summary.get("open_count") or len(open_positions))
    closed_count = int(summary.get("closed_count") or len(closed_trades))

    subject = (
        f"{EMAIL_SUBJECT_PREFIX} {report_title} | Net {_fmt_inr(net)} | "
        f"W/L {wins}/{losses} | Open {open_count} | {now_str}"
    )

    def pnl_color(v: float) -> str:
        return "#16a34a" if v > 0 else ("#dc2626" if v < 0 else "#334155")

    def row(cells: List[str]) -> str:
        return "<tr>" + "".join(f"<td style='padding:6px 8px;border-bottom:1px solid #e5e7eb;font-size:12px;white-space:nowrap'>{c}</td>" for c in cells) + "</tr>"

    open_rows = "".join(
        row([
            _html_escape(p.get("trade_id")),
            _html_escape(p.get("symbol")),
            _html_escape(p.get("qty")),
            _html_escape(_fmt_inr(p.get("entry_price"))),
            _html_escape(_fmt_inr(p.get("ltp"))),
            _html_escape(_fmt_inr(p.get("stop_loss"))),
            _html_escape(_fmt_inr(p.get("target_price"))),
            f"<span style='color:{pnl_color(float(p.get('unrealized_pnl') or 0.0))}'>{_html_escape(_fmt_inr(p.get('unrealized_pnl')))}</span>",
            _html_escape(p.get("entry_time")),
        ]) for p in open_positions
    ) or "<tr><td colspan='9' style='padding:8px;color:#64748b'>No active positions.</td></tr>"

    scan_events = payload.get("scan_events") or []
    pick_rows = "".join(
        row([
            _html_escape(e.get("time")),
            _html_escape(e.get("symbol")),
            _html_escape(e.get("status")),
            _html_escape(e.get("reason")),
            _html_escape(e.get("bucket")),
        ]) for e in scan_events[:40]
    ) or "<tr><td colspan='5' style='padding:8px;color:#64748b'>No pick/reject events recorded yet.</td></tr>"

    closed_rows = "".join(
        row([
            _html_escape(t.get("trade_id")),
            _html_escape(t.get("symbol")),
            _html_escape(t.get("qty")),
            _html_escape(_fmt_inr(t.get("entry_price"))),
            _html_escape(_fmt_inr(t.get("exit_price"))),
            _html_escape(_fmt_inr(t.get("gross_pnl"))),
            _html_escape(_fmt_inr(t.get("estimated_charges"))),
            f"<span style='color:{pnl_color(float(t.get('net_pnl') or 0.0))}'>{_html_escape(_fmt_inr(t.get('net_pnl')))}</span>",
            _html_escape(t.get("exit_reason")),
            _html_escape(t.get("entry_time")),
            _html_escape(t.get("exit_time")),
        ]) for t in closed_trades[:30]
    ) or "<tr><td colspan='11' style='padding:8px;color:#64748b'>No closed trades.</td></tr>"

    text = (
        f"{report_title}\n"
        f"Time: {now_str}\n"
        f"Bot: phase={phase} dry_run={dry_run} market={market}\n"
        f"Strategy: {strategy}\n"
        f"Open={open_count} Closed={closed_count} W/L={wins}/{losses}\n"
        f"Gross={_fmt_inr(gross)} Charges={_fmt_inr(charges)} Net={_fmt_inr(net)} Unrealized={_fmt_inr(unreal)}\n"
        f"Active positions: {len(open_positions)}\n"
        f"Closed trades shown: {min(len(closed_trades), 30)}\n"
        f"Pick/Reject events (latest {min(len(scan_events),40)}):\n"
        + "".join([f"- {e.get('time')} | {e.get('symbol')} | {e.get('status')} | {e.get('reason')} | {e.get('bucket')}\n" for e in scan_events[:40]])
    )

    html = f"""<!doctype html>
<html><body style="margin:0;padding:16px;background:#f8fafc;font-family:Arial,sans-serif;color:#0f172a;">
  <div style="max-width:980px;margin:0 auto;">
    <h2 style="margin:0 0 6px 0;">{_html_escape(report_title)}</h2>
    <div style="color:#475569;font-size:13px;margin-bottom:14px;">
      <b>Time:</b> {_html_escape(now_str)} &nbsp;|&nbsp;
      <b>Market:</b> {_html_escape(market)} &nbsp;|&nbsp;
      <b>Bot status:</b> {_html_escape(phase)} &nbsp;|&nbsp;
      <b>DRY_RUN:</b> {_html_escape(dry_run)} &nbsp;|&nbsp;
      <b>Strategy:</b> {_html_escape(strategy)}
    </div>

    <table style="width:100%;border-collapse:collapse;margin-bottom:14px;">
      <tr>
        <td style="background:#ffffff;border:1px solid #e5e7eb;padding:10px;"><div style="font-size:12px;color:#64748b;">Net P&amp;L</div><div style="font-size:20px;font-weight:700;color:{pnl_color(net)};">{_html_escape(_fmt_inr(net))}</div></td>
        <td style="background:#ffffff;border:1px solid #e5e7eb;padding:10px;"><div style="font-size:12px;color:#64748b;">Gross / Charges</div><div style="font-size:16px;font-weight:700;">{_html_escape(_fmt_inr(gross))} / {_html_escape(_fmt_inr(charges))}</div></td>
        <td style="background:#ffffff;border:1px solid #e5e7eb;padding:10px;"><div style="font-size:12px;color:#64748b;">Unrealized P&amp;L</div><div style="font-size:16px;font-weight:700;color:{pnl_color(unreal)};">{_html_escape(_fmt_inr(unreal))}</div></td>
        <td style="background:#ffffff;border:1px solid #e5e7eb;padding:10px;"><div style="font-size:12px;color:#64748b;">W / L / Open</div><div style="font-size:16px;font-weight:700;">{wins} / {losses} / {open_count}</div></td>
      </tr>
    </table>

    <div style="background:#ffffff;border:1px solid #e5e7eb;padding:12px;margin-bottom:14px;">
      <h3 style="margin:0 0 8px 0;font-size:15px;">Active Positions</h3>
      <table style="width:100%;border-collapse:collapse;">
        <thead><tr style="background:#f1f5f9;text-align:left;">
          <th style="padding:6px 8px;font-size:12px;">ID</th><th style="padding:6px 8px;font-size:12px;">Symbol</th><th style="padding:6px 8px;font-size:12px;">Qty</th>
          <th style="padding:6px 8px;font-size:12px;">Entry</th><th style="padding:6px 8px;font-size:12px;">Current</th><th style="padding:6px 8px;font-size:12px;">SL</th>
          <th style="padding:6px 8px;font-size:12px;">Target</th><th style="padding:6px 8px;font-size:12px;">Unrealized</th><th style="padding:6px 8px;font-size:12px;">Entry Time</th>
        </tr></thead>
        <tbody>{open_rows}</tbody>
      </table>
    </div>

    <div style="background:#ffffff;border:1px solid #e5e7eb;padding:12px;margin-bottom:14px;">
      <h3 style="margin:0 0 8px 0;font-size:15px;">Closed Trades</h3>
      <table style="width:100%;border-collapse:collapse;">
        <thead><tr style="background:#f1f5f9;text-align:left;">
          <th style="padding:6px 8px;font-size:12px;">ID</th><th style="padding:6px 8px;font-size:12px;">Symbol</th><th style="padding:6px 8px;font-size:12px;">Qty</th>
          <th style="padding:6px 8px;font-size:12px;">Entry</th><th style="padding:6px 8px;font-size:12px;">Exit</th><th style="padding:6px 8px;font-size:12px;">Gross</th>
          <th style="padding:6px 8px;font-size:12px;">Charges</th><th style="padding:6px 8px;font-size:12px;">Net</th><th style="padding:6px 8px;font-size:12px;">Reason</th>
          <th style="padding:6px 8px;font-size:12px;">Entry Time</th><th style="padding:6px 8px;font-size:12px;">Exit Time</th>
        </tr></thead>
        <tbody>{closed_rows}</tbody>
      </table>
    </div>

    <div style="background:#ffffff;border:1px solid #e5e7eb;padding:12px;margin-bottom:14px;">
      <h3 style="margin:0 0 8px 0;font-size:15px;">Picked / Rejected Stocks (latest)</h3>
      <table style="width:100%;border-collapse:collapse;">
        <thead><tr style="background:#f1f5f9;text-align:left;">
          <th style="padding:6px 8px;font-size:12px;">Time (IST)</th><th style="padding:6px 8px;font-size:12px;">Symbol</th><th style="padding:6px 8px;font-size:12px;">Status</th>
          <th style="padding:6px 8px;font-size:12px;">Reason</th><th style="padding:6px 8px;font-size:12px;">Bucket</th>
        </tr></thead>
        <tbody>{pick_rows}</tbody>
      </table>
      <div style="color:#64748b;font-size:11px;margin-top:6px;">Includes picked candidates and rejection reasons (entry checks / order rejects). Useful for "why no trade".</div>
    </div>

    <div style="color:#64748b;font-size:12px;">
      Report generated at {_html_escape(now_str)}. DRY_RUN={_html_escape(dry_run)}. Budget={_html_escape(cfg.get('daily_budget_inr'))}, Leverage={_html_escape(cfg.get('leverage'))}.
    </div>
  </div>
</body></html>"""
    return subject, text, html


class EmailReporter:
    """Non-blocking email reporter with dedupe. Never affects trading decisions."""

    def __init__(self, ctx: Any, logger: Optional[logging.Logger] = None) -> None:
        self.ctx = ctx
        self.logger = logger or ctx.logger
        self.enabled = bool(EMAIL_REPORTING_ENABLED)
        self.interval_sec = max(60, int(EMAIL_REPORT_INTERVAL_MIN) * 60)
        self.summary_time = _parse_hhmm(EMAIL_DAILY_SUMMARY_TIME, dt_time(15, 30))
        self._lock = threading.Lock()
        self._sent_keys: Set[str] = set()
        self._last_periodic_ts: float = 0.0
        self._daily_summary_sent_date: Optional[str] = None

    def _can_send_now(self, reason: str) -> Tuple[bool, str]:
        if not self.enabled:
            return False, "email_disabled"
        if not _email_reporting_configured():
            return False, "email_not_configured"
        # Safety: never emit emails from simulation context
        if str(getattr(self.ctx, "mode", "LIVE")) == "SIMULATION":
            return False, "simulation_mode"
        return True, "ok"

    def _mark_sent(self, key: str) -> bool:
        with self._lock:
            if key in self._sent_keys:
                return False
            self._sent_keys.add(key)
            # keep set bounded
            if len(self._sent_keys) > 5000:
                # drop oldest-ish arbitrary items (set has no order; simple reset keeping recent day summary marker)
                keep = {k for k in self._sent_keys if k.startswith("daily_summary:")}
                self._sent_keys = keep
                self._sent_keys.add(key)
            return True

    def _send_sync(self, subject: str, text: str, html: str) -> None:
        msg = MIMEMultipart("alternative")
        msg["Subject"] = subject
        msg["From"] = EMAIL_FROM or EMAIL_SMTP_USER
        msg["To"] = EMAIL_TO
        msg.attach(MIMEText(text, "plain", "utf-8"))
        msg.attach(MIMEText(html, "html", "utf-8"))

        recipients = [addr.strip() for addr in EMAIL_TO.split(",") if addr.strip()]
        with smtplib.SMTP(EMAIL_SMTP_HOST, EMAIL_SMTP_PORT, timeout=EMAIL_TIMEOUT_SEC) as server:
            server.ehlo()
            server.starttls()
            server.ehlo()
            server.login(EMAIL_SMTP_USER, EMAIL_SMTP_APP_PASSWORD)
            server.sendmail(msg["From"], recipients, msg.as_string())

    def send_async(self, report_title: str, dedupe_key: Optional[str] = None, force: bool = False) -> bool:
        ok, reason = self._can_send_now(report_title)
        if not ok:
            self.logger.info(f"[EMAIL] skipped ({reason}) title={report_title}")
            return False

        if dedupe_key and not force:
            if not self._mark_sent(dedupe_key):
                self.logger.info(f"[EMAIL] duplicate skipped key={dedupe_key}")
                return False
        elif dedupe_key and force:
            with self._lock:
                self._sent_keys.add(dedupe_key)

        payload = self.ctx.to_api_payload()
        subject, text, html = build_dashboard_report(payload, report_title=report_title)

        def _worker() -> None:
            try:
                self._send_sync(subject, text, html)
                self.logger.info(f"[EMAIL] sent title={report_title} to={EMAIL_TO}")
            except Exception as exc:
                # do not leak credentials
                self.logger.warning(f"[EMAIL] send failed title={report_title}: {type(exc).__name__}: {exc}")

        threading.Thread(target=_worker, daemon=True, name="email-reporter").start()
        return True

    def maybe_send_periodic(self, now_ist: Optional[datetime] = None) -> bool:
        if not (self.enabled and EMAIL_SEND_PERIODIC):
            return False
        now_ist = now_ist or datetime.now(IST)
        ts = now_ist.timestamp()
        with self._lock:
            if self._last_periodic_ts and (ts - self._last_periodic_ts) < self.interval_sec:
                return False
            # reserve slot to avoid duplicate periodic sends from tight loops
            self._last_periodic_ts = ts
        # periodic dedupe by 30-min bucket
        bucket = int(ts // self.interval_sec)
        return self.send_async("30-min Dashboard Update", dedupe_key=f"periodic:{bucket}", force=False)

    def maybe_send_daily_summary(self, now_ist: Optional[datetime] = None) -> bool:
        if not (self.enabled and EMAIL_SEND_DAILY_SUMMARY):
            return False
        now_ist = now_ist or datetime.now(IST)
        if now_ist.time() < self.summary_time:
            return False
        day = now_ist.strftime("%Y-%m-%d")
        with self._lock:
            if self._daily_summary_sent_date == day:
                return False
            self._daily_summary_sent_date = day
        return self.send_async("Daily 3:30 PM Summary", dedupe_key=f"daily_summary:{day}", force=True)

    def notify_trade_entry(self, trade: Dict[str, Any]) -> bool:
        if not (self.enabled and EMAIL_SEND_ON_ENTRY):
            return False
        trade_id = str(trade.get("trade_id") or "")
        sym = str(trade.get("symbol") or "")
        return self.send_async(f"Trade Entered: {sym}", dedupe_key=f"entry:{trade_id}", force=False)

    def notify_trade_exit(self, trade: Dict[str, Any]) -> bool:
        if not (self.enabled and EMAIL_SEND_ON_EXIT):
            return False
        trade_id = str(trade.get("trade_id") or "")
        sym = str(trade.get("symbol") or "")
        reason = str(trade.get("exit_reason") or "")
        return self.send_async(f"Trade Exited: {sym} ({reason})", dedupe_key=f"exit:{trade_id}:{reason}", force=False)

def log_session_summary(
    logger: logging.Logger,
    state: DailyTradeState,
    scans_completed: int,
    skips_by_reason: Dict[str, int],
    label: str = "SESSION SUMMARY",
) -> None:
    stats = state.summary_stats()
    skip_breakdown = (
        ", ".join(f"{k}={v}" for k, v in sorted(skips_by_reason.items()))
        if skips_by_reason
        else "none"
    )
    logger.info(
        f"=== {label} ({stats['date']}) === "
        f"scans={scans_completed} | skips=[{skip_breakdown}] | "
        f"trades={stats['closed_count']} closed / {stats['open_count']} open "
        f"(W:{stats['wins']} L:{stats['losses']}) | "
        f"gross=₹{stats['gross_pnl']:.2f} | charges=₹{stats['estimated_charges']:.2f} | "
        f"net=₹{stats['net_pnl']:.2f} | unrealized=₹{stats['unrealized_pnl']:.2f}"
    )
    for t in state.closed_trades_snapshot():
        logger.info(
            f"  {t['trade_id']} | {t['symbol']} | qty={t['qty']} | "
            f"₹{t['entry_price']:.2f} ({t['entry_time']}) -> ₹{t['exit_price']:.2f} ({t['exit_time']}) | "
            f"{t['exit_reason']} | net=₹{t['net_pnl']:.2f}"
        )


_RATE_LIMIT_MARKERS = (
    "exceeding access rate",
    "exceeding rate limit",
    "too many requests",
    "rate limit exceeded",
    "ab1021",
)


def _rate_limit_reason(value: Any) -> Optional[str]:
    """Return a reason string when an API response/exception is a throttle."""
    try:
        text = str(value)
    except Exception:
        return None
    lowered = text.lower()
    if any(marker in lowered for marker in _RATE_LIMIT_MARKERS):
        return text
    if isinstance(value, dict):
        code = str(value.get("errorcode") or value.get("errorCode") or "").strip().lower()
        # AB1004 is a malformed/invalid request, not a throttle: treating it as one
        # used to trigger a global candle cooldown and starve every later symbol.
        if code in ("ab1021", "ab1022"):
            return text
    return None


def _short_reason(value: Any, limit: int = 90) -> str:
    """One-line, bounded reason text for logs."""
    text = " ".join(str(value).split())
    return text[:limit] + ("…" if len(text) > limit else "")


class PacedCandleFetcher:
    """Rate-limits getCandleData, enforces per-minute/hour caps, and caches bars.

    SmartAPI counts every retry against the quota, so a throttle triggers an
    immediate cooldown instead of a same-second retry.
    """

    def __init__(
        self,
        raw_fetch_fn: Callable[[Dict[str, Any]], Any],
        logger: logging.Logger,
        min_interval_sec: float = CANDLE_MIN_INTERVAL_SEC,
        max_retries: int = 2,
        cooldown_sec: float = RATE_LIMIT_COOLDOWN_SEC,
        max_cooldown_sec: float = MAX_RATE_LIMIT_COOLDOWN_SEC,
        max_per_minute: int = CANDLE_MAX_PER_MINUTE,
        max_per_hour: int = CANDLE_MAX_PER_HOUR,
        state_path: Optional[Path] = None,
    ) -> None:
        self.raw_fetch_fn = raw_fetch_fn
        self.logger = logger
        self.min_interval_sec = min_interval_sec
        self.max_retries = max_retries
        self.cooldown_sec = cooldown_sec
        self.max_cooldown_sec = max_cooldown_sec
        self.max_per_minute = max(1, max_per_minute)
        self.max_per_hour = max(1, max_per_hour)
        self.state_path = state_path
        self._last_ts = 0.0
        self._cooldown_until = 0.0
        self._throttle_streak = 0
        self._last_rate_limit_ts = 0.0
        self._minute_ts: Deque[float] = deque()
        self._hour_ts: Deque[float] = deque()
        self._cache: Dict[Tuple[str, str], List[Any]] = {}
        self.last_rate_limit_msg: Optional[str] = None
        self.total_requests = 0
        self.total_cache_hits = 0
        self.total_rate_limits = 0
        self._load_cooldown_state()

    def _load_cooldown_state(self) -> None:
        """Honour a server-side throttle left over from a previous run/restart."""
        if not self.state_path:
            return
        try:
            if not self.state_path.exists():
                return
            data = json.loads(self.state_path.read_text(encoding="utf-8"))
            until_epoch = float(data.get("cooldown_until_epoch", 0.0))
            streak = int(data.get("throttle_streak", 0))
            remaining = until_epoch - time.time()
            if remaining > 0:
                self._cooldown_until = time.monotonic() + remaining
                self._throttle_streak = max(0, streak)
                self.last_rate_limit_msg = (
                    f"restored cooldown from previous run ({remaining:.0f}s remaining, "
                    f"streak={self._throttle_streak})"
                )
                self.logger.warning(
                    f"Restored candle rate-limit cooldown from previous run: "
                    f"{remaining:.0f}s remaining (streak={self._throttle_streak})."
                )
        except Exception as exc:
            self.logger.debug(f"Could not restore candle cooldown state: {exc}")

    def _save_cooldown_state(self) -> None:
        if not self.state_path:
            return
        try:
            remaining = max(0.0, self._cooldown_until - time.monotonic())
            payload = {
                "cooldown_until_epoch": time.time() + remaining,
                "throttle_streak": self._throttle_streak,
                "updated_at": datetime.now(IST).isoformat(timespec="seconds"),
            }
            self.state_path.parent.mkdir(parents=True, exist_ok=True)
            tmp_path = self.state_path.with_suffix(".tmp")
            tmp_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
            os.replace(tmp_path, self.state_path)
        except Exception as exc:
            self.logger.debug(f"Could not save candle cooldown state: {exc}")

    def is_in_cooldown(self) -> bool:
        return time.monotonic() < self._cooldown_until

    def cooldown_remaining_sec(self) -> int:
        return max(0, int(self._cooldown_until - time.monotonic()))

    @staticmethod
    def _window_wait(timestamps: Deque[float], window_sec: float, limit: int) -> float:
        now = time.monotonic()
        while timestamps and (now - timestamps[0]) >= window_sec:
            timestamps.popleft()
        if len(timestamps) >= limit:
            return max(0.0, window_sec - (now - timestamps[0]))
        return 0.0

    def _pace(self) -> None:
        now = time.monotonic()
        wait = max(
            self.min_interval_sec - (now - self._last_ts),
            self._window_wait(self._minute_ts, 60.0, self.max_per_minute),
            self._window_wait(self._hour_ts, 3600.0, self.max_per_hour),
        )
        if wait > 0:
            time.sleep(wait)
        _api_gate.wait(CANDLE_QUOTE_GAP_SEC)
        now = time.monotonic()
        self._last_ts = now
        self._minute_ts.append(now)
        self._hour_ts.append(now)
        self.total_requests += 1

    def _trigger_cooldown(self, reason: str) -> float:
        now = time.monotonic()
        # A throttle hours (or even minutes) after the previous one is a new burst,
        # not a continuing streak: do not let the backoff escalate all session.
        if (
            self._throttle_streak
            and self._last_rate_limit_ts
            and (now - self._last_rate_limit_ts) > RATE_LIMIT_STREAK_RESET_SEC
        ):
            self._throttle_streak = 0
        self._throttle_streak += 1
        self._last_rate_limit_ts = now
        self.total_rate_limits += 1
        base = self.cooldown_sec * (2 ** (self._throttle_streak - 1))
        duration = min(base, self.max_cooldown_sec)
        duration += random.uniform(0.0, min(3.0, duration * 0.05))
        self._cooldown_until = time.monotonic() + duration
        self.last_rate_limit_msg = (
            f"{datetime.now(IST).strftime('%H:%M:%S')} - {reason} ({duration:.0f}s, "
            f"streak={self._throttle_streak})"
        )
        self._save_cooldown_state()
        return duration

    def fetch(
        self,
        payload: Dict[str, Any],
        cache_key: Optional[Tuple[str, str]] = None,
        use_cache: bool = False,
        wait_on_cooldown: bool = False,
    ) -> Optional[List[Any]]:
        if use_cache and cache_key and cache_key in self._cache:
            cached = self._cache[cache_key]
            self.total_cache_hits += 1
            self.logger.info(
                f"Candle cache hit {payload.get('interval')} token={payload.get('symboltoken')} "
                f"({len(cached)} bars)"
            )
            return cached
        if self.is_in_cooldown():
            if not wait_on_cooldown:
                return None
            wait_s = max(1, self.cooldown_remaining_sec() + 1)
            self.logger.info(f"Waiting {wait_s}s for candle rate-limit cooldown before {payload.get('symboltoken')}...")
            time.sleep(wait_s)

        for attempt in range(1, self.max_retries + 1):
            self._pace()
            try:
                resp = self.raw_fetch_fn(payload)
            except Exception as exc:
                reason = _rate_limit_reason(exc)
                if reason is not None:
                    duration = self._trigger_cooldown(reason)
                    self.logger.warning(
                        f"Candle rate limit hit for {payload.get('symboltoken')} "
                        f"[{_short_reason(reason)}]; pausing historical requests for "
                        f"{duration:.0f}s (streak={self._throttle_streak})."
                    )
                    return None
                if attempt < self.max_retries:
                    backoff = min(2.0 * attempt, 6.0)
                    self.logger.warning(
                        f"getCandleData transient error ({payload.get('symboltoken')}) "
                        f"attempt {attempt}/{self.max_retries}; sleep {backoff:.1f}s: {exc}"
                    )
                    time.sleep(backoff)
                    continue
                self.logger.warning(
                    f"getCandleData error ({payload.get('interval')}, {payload.get('symboltoken')}): {exc}"
                )
                return None

            if isinstance(resp, dict) and str(resp.get("status")).lower() == "true":
                candles = resp.get("data") or []
                if candles:
                    self.logger.info(
                        f"Candle API {payload.get('interval')} "
                        f"token={payload.get('symboltoken')} -> {len(candles)} bars"
                    )
                    if self._throttle_streak:
                        self._throttle_streak = 0
                        self._save_cooldown_state()
                    if use_cache and cache_key and len(candles) >= 1:
                        self._cache[cache_key] = candles
                    return candles
                self.logger.warning(
                    f"getCandleData returned no candles ({payload.get('interval')}, "
                    f"{payload.get('symboltoken')})"
                )
                return None

            reason = _rate_limit_reason(resp)
            if reason is not None:
                duration = self._trigger_cooldown(reason)
                self.logger.warning(
                    f"Candle rate limit response for {payload.get('symboltoken')} "
                    f"[{_short_reason(reason)}]; pausing historical requests for "
                    f"{duration:.0f}s (streak={self._throttle_streak})."
                )
                return None

            self.logger.warning(
                f"getCandleData non-ok response ({payload.get('symboltoken')}): {resp}"
            )
            return None

        return None


def get_available_margin(smart_api: Any, fallback_budget: float, logger: logging.Logger) -> float:
    """Query SmartApi rmsLimit() for available funds; fall back safely if needed."""
    if smart_api is None:
        return fallback_budget
    try:
        rms = smart_api.rmsLimit()
        if isinstance(rms, dict) and rms.get("status") is True and isinstance(rms.get("data"), dict):
            data = rms["data"]
            for field in ("availablecash", "availablelimitmargin", "net"):
                raw = data.get(field)
                if raw not in (None, ""):
                    val = float(raw)
                    if val > 0:
                        return val
        logger.warning(f"rmsLimit() unexpected response; using budget ₹{fallback_budget:.2f}: {rms}")
    except Exception as exc:
        logger.warning(f"rmsLimit() error; using budget ₹{fallback_budget:.2f}: {exc}")
    return fallback_budget


def calculate_order_qty(
    smart_api: Any,
    ltp: float,
    logger: logging.Logger,
    budget: float = DAILY_BUDGET_INR,
    leverage: float = LEVERAGE,
    min_shares: int = MIN_AFFORDABLE_SHARES,
    dry_run: bool = DRY_RUN,
    committed_margin: float = 0.0,
    max_per_trade_budget: float = MAX_CAPITAL_PER_TRADE_INR,
    max_total_margin: float = USABLE_MARGIN_INR,
) -> Tuple[int, float, float]:
    """Return (qty, effective_budget, notional_exposure) capped per trade & open margin."""
    if ltp <= 0:
        return 0, 0.0, 0.0

    if max_total_margin > 0:
        budget = min(budget, max_total_margin)
    remaining_budget = max(0.0, budget - committed_margin)
    if max_per_trade_budget > 0:
        remaining_budget = min(remaining_budget, max_per_trade_budget)
    effective_budget = remaining_budget
    if not dry_run:
        # In live mode use actual Angel One wallet balance, but never exceed
        # the remaining paper-margin budget (keeps the 90% cap effective).
        live_funds = get_available_margin(smart_api, remaining_budget, logger)
        effective_budget = min(live_funds, remaining_budget)

    if effective_budget <= 0:
        return 0, 0.0, 0.0

    exposure = effective_budget * leverage
    qty = int(exposure // ltp)
    if qty < min_shares:
        return 0, effective_budget, exposure
    return qty, effective_budget, exposure


def load_env_file(logger: Optional[logging.Logger] = None) -> Optional[Path]:
    """Ensure .env is loaded (early) and aliases are normalized. No secrets logged."""
    _load_env_early()
    _normalize_env_aliases()
    loaded_path = ENV_PATH if ENV_PATH.exists() else None
    if logger is not None and loaded_path is not None:
        logger.info(f"Loaded environment variables from {loaded_path}")
    return loaded_path


def _extract_preopen_date_str(payload: Dict[str, Any]) -> Optional[str]:
    """Best-effort extraction of NSE pre-open date (YYYY-MM-DD) from API payload."""
    candidates: List[str] = []
    for key in ("timestamp", "timeStamp", "asOf", "date"):
        v = payload.get(key)
        if isinstance(v, str) and v.strip():
            candidates.append(v.strip())
    data = payload.get("data")
    if isinstance(data, list) and data:
        first = data[0] if isinstance(data[0], dict) else {}
        meta = first.get("metadata", {}) if isinstance(first.get("metadata"), dict) else {}
        detail = first.get("detail", {}) if isinstance(first.get("detail"), dict) else {}
        pom = detail.get("preOpenMarket", {}) if isinstance(detail.get("preOpenMarket"), dict) else {}
        for src in (meta, pom, detail):
            for key in ("lastUpdateTime", "timestamp", "timeStamp", "updateTime"):
                v = src.get(key)
                if isinstance(v, str) and v.strip():
                    candidates.append(v.strip())

    for raw in candidates:
        s = raw.strip()
        # Common formats: "09-Dec-2024 09:07:23", "04-Dec-2026 09:07:23", ISO, "09-Dec-2024"
        for fmt in ("%d-%b-%Y %H:%M:%S", "%d-%b-%Y", "%Y-%m-%d %H:%M:%S", "%Y-%m-%dT%H:%M:%S%z", "%Y-%m-%dT%H:%M:%S", "%Y-%m-%d"):
            try:
                dt = datetime.strptime(s[:len(s)], fmt)
                return dt.date().isoformat()
            except Exception:
                continue
        # Try to pick a dd-Mon-yyyy token inside string
        m = re.search(r"(\d{2}-[A-Za-z]{3}-\d{4})", s)
        if m:
            try:
                return datetime.strptime(m.group(1), "%d-%b-%Y").date().isoformat()
            except Exception:
                pass
        m = re.search(r"(\d{4}-\d{2}-\d{2})", s)
        if m:
            return m.group(1)
    return None


def download_preopen_from_nse(
    logger: Optional[logging.Logger] = None,
    wait_for_today: bool = True,
    max_wait_sec: int = 30 * 60,
) -> Optional[List[Dict[str, Any]]]:
    """Download NSE pre-open market data and return list of dicts.

    Safety: for live pre-open selection, do not proceed with stale/older data.
    Wait until NSE pre-open order collection is closed (default 09:08 IST), then fetch today's data.
    """
    def _log(msg: str, level: str = "info") -> None:
        if not logger:
            return
        getattr(logger, level, logger.info)(msg)

    deadline = time.time() + max(0, int(max_wait_sec))
    last_err: Optional[str] = None
    attempt = 0
    while True:
        attempt += 1
        now_ist = datetime.now(IST)
        today_iso = now_ist.strftime("%Y-%m-%d")
        today_str = now_ist.strftime("%d-%b-%Y")

        # NSE pre-open order collection closes at 09:08 IST (pre-open session).
        # Do not proceed before collection close to avoid partial/older snapshot.
        if now_ist.time() < NSE_PREOPEN_COLLECTION_CLOSE:
            if wait_for_today:
                target_dt = datetime.combine(now_ist.date(), NSE_PREOPEN_COLLECTION_CLOSE, tzinfo=IST)
                wait_sec = int((target_dt - now_ist).total_seconds())
                wait_sec = max(5, min(wait_sec, 60))
                _log(
                    f"Pre-open: before collection close {NSE_PREOPEN_COLLECTION_CLOSE.strftime('%H:%M')} IST "
                    f"({now_ist.strftime('%H:%M:%S')}); waiting {wait_sec}s for today's pre-open data (no older CSV/data)."
                )
                if time.time() >= deadline:
                    _log("Pre-open: timed out waiting for pre-open collection close; refusing to use older data.", "warning")
                    return None
                time.sleep(wait_sec)
                continue
            _log("Pre-open: before collection close and waiting disabled; refusing to use older pre-open data.", "warning")
            return None

        try:
            url = "https://www.nseindia.com/api/market-data-pre-open?key=ALL"
            headers = {
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36",
                "Accept": "application/json",
                "Referer": "https://www.nseindia.com/",
            }
            _log(f"Downloading pre-open data from NSE for {today_str} (attempt {attempt})...")
            req = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(req, timeout=15) as response:
                data = json.loads(response.read().decode("utf-8"))

            payload_date = _extract_preopen_date_str(data) if isinstance(data, dict) else None
            if wait_for_today and payload_date and payload_date != today_iso:
                _log(f"Pre-open: NSE data date {payload_date} != today {today_iso}; waiting for today's file/data (no older CSV/data).", "warning")
                if time.time() >= deadline:
                    return None
                time.sleep(30)
                continue

            stocks = []
            if isinstance(data, dict) and data.get("data"):
                for item in data["data"]:
                    metadata = item.get("metadata", {}) if isinstance(item, dict) else {}
                    detail = item.get("detail", {}) if isinstance(item, dict) else {}
                    preopen = detail.get("preOpenMarket", {}) if isinstance(detail.get("preOpenMarket"), dict) else {}
                    symbol = metadata.get("symbol", "")
                    prev_close = metadata.get("previousClose", 0)
                    final_price = preopen.get("finalPrice", 0)
                    final_volume = preopen.get("totalTradedVolume", 0)
                    change = preopen.get("Change", 0)
                    pct_change = preopen.get("perChange", 0)
                    year_high = metadata.get("yearHigh", 0)
                    year_low = metadata.get("yearLow", 0)
                    if symbol and final_price > 0 and final_volume > 0:
                        stocks.append({
                            'symbol': symbol,
                            'prev_close': prev_close,
                            'price': final_price,
                            'volume': final_volume,
                            'change': change,
                            'pct_change': pct_change,
                            'year_high': year_high,
                            'year_low': year_low,
                            'preopen_date': payload_date or today_iso,
                        })

            if stocks:
                # If API gave no explicit date, accept only after collection-close same-day fetch.
                if wait_for_today and payload_date is None and datetime.now(IST).date().isoformat() != today_iso:
                    _log("Pre-open: unable to confirm today's date and date changed; refusing stale data.", "warning")
                    return None
                _log(f"Downloaded {len(stocks)} stocks from NSE pre-open API (date={payload_date or today_iso})")
                return stocks

            last_err = "NSE pre-open API returned no usable data"
            _log(last_err, "warning")
        except urllib.error.HTTPError as exc:
            last_err = f"HTTP {exc.code}"
            _log(f"Failed to download from NSE ({last_err})", "warning")
        except Exception as exc:
            last_err = f"{type(exc).__name__}: {exc}"
            _log(f"Failed to download pre-open data from NSE: {last_err}", "warning")

        if not wait_for_today or time.time() >= deadline:
            return None
        time.sleep(30)





def _to_float(value: Any, default: float = 0.0) -> float:
    """Parse Moneycontrol/NSE strings like '1,307', '4.37%', '-' safely."""
    if value is None:
        return default
    text = str(value).replace(",", "").replace("%", "").strip()
    if text in ("", "-", "--", "NA", "N/A"):
        return default
    try:
        return float(text)
    except (TypeError, ValueError):
        return default


# Compact ETF/index-tracker symbols in the Angel scrip master (e.g. HDFCNEXT50,
# IDFNIFTYET, NIFTYBEES) are not companies; exclude them from activity ranking.
_ETF_SYMBOL_MARKERS: Tuple[str, ...] = (
    "BEES",
    "ETF",
    "NIFTY",
    "SENSEX",
    "NEXT50",
    "JUNIOR",
    "LIQUID",
    "MON100",
    "MOM100",
    "NV20",
    "NIF50",
    "NIFBK",
    "GOLD",
    "SILVER",
)


def _looks_like_etf(symbol: Any, name: Any = "") -> bool:
    text = f"{symbol or ''} {name or ''}".upper()
    return any(marker in text for marker in _ETF_SYMBOL_MARKERS)


def _moneycontrol_rows_from_html(html: str, source: str) -> List[Dict[str, Any]]:
    """Extract the market-stats rows embedded in Moneycontrol's __NEXT_DATA__."""
    match = re.search(
        r'<script id="__NEXT_DATA__" type="application/json">(.*?)</script>',
        html,
        re.S,
    )
    if not match:
        return []
    try:
        payload = json.loads(match.group(1))
        rows = (
            payload.get("props", {})
            .get("pageProps", {})
            .get("marketStatsData", {})
            .get("marketStatsOverviewData", {})
            .get("list", [])
        )
    except (TypeError, ValueError, AttributeError):
        return []

    parsed: List[Dict[str, Any]] = []
    for row in rows or []:
        if not isinstance(row, dict):
            continue
        symbol = str(row.get("symbol") or "").strip()
        exchange = str(row.get("exchange") or "").strip().upper()
        if not symbol or exchange not in ("NSE", "N"):
            continue
        if str(row.get("type") or "Stock").strip().lower() not in ("stock", "equity"):
            continue
        # Ignore ETFs / index trackers; they have no meaningful sector move.
        name = str(row.get("stockName") or "").upper()
        if _looks_like_etf(symbol, name):
            continue
        parsed.append(
            {
                "symbol": _normalise_symbol(symbol),
                "name": row.get("stockName") or symbol,
                "price": _to_float(row.get("currentPrice")),
                "prev_close": _to_float(row.get("prevClose")),
                "pct_change": _to_float(row.get("perChange")),
                "volume": int(_to_float(row.get("volume"))),
                "value_cr": _to_float(row.get("value")),
                "vol_multiplier": _to_float(row.get("volMultiplier")),
                "source": source,
            }
        )
    return parsed


def _parse_nse_num(value):
    """Parse NSE numeric strings like 200.65 L, 272.56 Cr, 64.55 K."""
    if value is None:
        return 0.0
    if isinstance(value, (int, float)):
        return float(value)
    text = str(value).replace(',', '').strip().upper()
    if not text or text == '-':
        return 0.0
    mult = 1.0
    if text.endswith('CR'):
        mult = 1e7
        text = text[:-2].strip()
    elif text.endswith('L'):
        mult = 1e5
        text = text[:-1].strip()
    elif text.endswith('K'):
        mult = 1e3
        text = text[:-1].strip()
    try:
        return float(text) * mult
    except (TypeError, ValueError):
        return 0.0


def fetch_nse_movers(logger=None, top_n=None, sources=None):
    """Fetch NSE Top Gainers/Losers (live-analysis variations).

    Uses the same NSE endpoint as the website Top Gainers/Losers page.
    Returns rows normalized to activity-row shape so they can merge into the
    trading universe and be marked as MOMENTUM (sector-gate bypass).
    """
    if not USE_NSE_MOVERS_UNIVERSE:
        return []
    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0 Safari/537.36",
        "Accept": "application/json,text/plain,*/*",
        "Accept-Language": "en-US,en;q=0.9",
        "Referer": "https://www.nseindia.com/",
    }
    cookie = ""
    try:
        warm = urllib.request.Request("https://www.nseindia.com", headers={**headers, "Accept": "text/html"})
        with urllib.request.urlopen(warm, timeout=MONEYCONTROL_TIMEOUT_SEC) as resp:
            cookie = resp.headers.get("Set-Cookie", "") or ""
            resp.read()
    except Exception:
        cookie = ""

    data = None
    for url in (
        "https://www.nseindia.com/api/live-analysis-variations?index=gainers",
        "https://www.nseindia.com/api/live-analysis-variations?index=loosers",
    ):
        try:
            req = urllib.request.Request(url, headers={**headers, "Cookie": cookie})
            with urllib.request.urlopen(req, timeout=MONEYCONTROL_TIMEOUT_SEC) as resp:
                data = json.loads(resp.read().decode("utf-8", "ignore"))
            break
        except Exception as exc:
            if logger:
                logger.warning(f"NSE movers fetch failed ({url}): {exc}")
            data = None
    if not isinstance(data, dict):
        return []

    want_sources = tuple(sources or NSE_MOVERS_SOURCES)
    combined = {}
    for src in want_sources:
        block = data.get(src)
        rows = block.get("data") if isinstance(block, dict) else None
        if not isinstance(rows, list):
            continue
        for item in rows:
            if not isinstance(item, dict):
                continue
            symbol = str(item.get("symbol") or "").strip().upper()
            if not symbol:
                continue
            ltp = _as_float(item.get("ltp")) or _as_float(item.get("lastPrice")) or 0.0
            prev_close = _as_float(item.get("prev_price")) or _as_float(item.get("previousClose"))
            open_px = _as_float(item.get("open_price")) or _as_float(item.get("open"))
            high = _as_float(item.get("high_price")) or _as_float(item.get("dayHigh"))
            low = _as_float(item.get("low_price")) or _as_float(item.get("dayLow"))
            pct_change = _as_float(item.get("perChange")) or _as_float(item.get("pChange")) or 0.0
            volume = int(_parse_nse_num(item.get("trade_quantity")) or _parse_nse_num(item.get("totalTradedVolume")))
            turnover = _parse_nse_num(item.get("turnover"))
            if turnover <= 0 and ltp > 0 and volume > 0:
                turnover = ltp * volume
            if ltp <= 0:
                continue
            if not (PREOPEN_MIN_PRICE <= ltp <= PREOPEN_MAX_PRICE):
                continue
            if volume < PREOPEN_MIN_VOLUME:
                continue
            gap_pct = (
                _compute_pct_change(prev_close, open_px)
                if prev_close and prev_close > 0 and open_px
                else 0.0
            )
            row = {
                "symbol": symbol,
                "name": symbol,
                "price": round(ltp, 2),
                "prev_close": prev_close,
                "open": open_px,
                "high": high,
                "low": low,
                "pct_change": round(pct_change, 2),
                "gap_pct": round(gap_pct, 2),
                "volume": volume,
                "turnover_inr": turnover,
                "value_cr": round(turnover / 1e7, 2),
                "vol_multiplier": 0.0,
                "source": f"nse_{src.lower()}",
            }
            key = _normalise_symbol(symbol)
            existing = combined.get(key)
            if existing is None or (row["turnover_inr"], abs(row["pct_change"])) > (existing["turnover_inr"], abs(existing["pct_change"])):
                combined[key] = row

    ranked = sorted(combined.values(), key=lambda r: (r["turnover_inr"], abs(r["pct_change"]), r["volume"]), reverse=True)
    limit = NSE_MOVERS_TOP_STOCKS if top_n is None else top_n
    result = ranked[: max(0, limit)]
    if logger:
        logger.info(f"NSE movers: {len(result)} stocks (sources={','.join(want_sources)})")
        for row in result[:5]:
            logger.info(f"  nse mover {row['symbol']}: {row['pct_change']:+.2f}% Rs{row['value_cr']:.1f}cr gap={row['gap_pct']:+.2f}%")
    return result


def fetch_moneycontrol_active_stocks(
    logger: Optional[logging.Logger] = None,
    top_n: Optional[int] = None,
) -> List[Dict[str, Any]]:
    """Fetch large-activity NSE stocks from Moneycontrol market-stats pages.

    Uses the same public pages as the website (volume shockers + most active).
    Returns rows sorted by activity, de-duplicated by symbol.
    """
    if not USE_ACTIVITY_UNIVERSE:
        return []

    headers = {
        "User-Agent": (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
            "(KHTML, like Gecko) Chrome/131.0 Safari/537.36"
        ),
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.9",
    }

    combined: Dict[str, Dict[str, Any]] = {}
    for slug in MONEYCONTROL_ACTIVITY_SLUGS:
        url = f"https://www.moneycontrol.com/stocks/market-stats/{slug}/"
        try:
            req = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(req, timeout=MONEYCONTROL_TIMEOUT_SEC) as response:
                html = response.read().decode("utf-8", "ignore")
            rows = _moneycontrol_rows_from_html(html, slug)
            if logger:
                logger.info(f"Moneycontrol {slug}: {len(rows)} NSE activity stocks")
        except Exception as exc:
            if logger:
                logger.warning(f"Moneycontrol {slug} fetch failed: {exc}")
            continue

        for row in rows:
            key = _normalise_symbol(row["symbol"])
            existing = combined.get(key)
            if existing is None:
                combined[key] = row
                continue
            # Keep the strongest signal when a symbol appears on both pages.
            if (row["vol_multiplier"], row["value_cr"]) > (
                existing["vol_multiplier"],
                existing["value_cr"],
            ):
                combined[key] = row

    ranked = sorted(
        combined.values(),
        key=lambda r: (r["vol_multiplier"], r["value_cr"], r["volume"]),
        reverse=True,
    )
    limit = MONEYCONTROL_TOP_STOCKS if top_n is None else top_n
    return ranked[: max(0, limit)]


def _is_momentum_sector(sector: str) -> bool:
    """True when this entry comes from the high-activity screen."""
    return (
        BYPASS_SECTOR_FILTER_FOR_ACTIVE_STOCKS
        and str(sector or "").strip().upper() == ACTIVITY_SECTOR
    )


def merge_activity_universe(
    universe: List[Tuple[str, str]],
    logger: Optional[logging.Logger] = None,
    activity_rows: Optional[List[Dict[str, Any]]] = None,
    smart_api: Any = None,
) -> List[Tuple[str, str]]:
    """Append live/Moneycontrol activity stocks and mark them for sector-gate bypass."""
    if not universe or not USE_ACTIVITY_UNIVERSE:
        return universe

    activity = (
        activity_rows
        if activity_rows is not None
        else get_activity_rows(smart_api=smart_api, logger=logger)
    )
    if not activity:
        if logger:
            logger.warning("Activity list unavailable; keeping base universe only")
        return universe

    order: List[str] = []
    sector_by_symbol: Dict[str, str] = {}
    display_by_symbol: Dict[str, str] = {}
    for symbol, sector in universe:
        key = _normalise_symbol(symbol)
        if not key:
            continue
        if key not in sector_by_symbol:
            order.append(key)
            display_by_symbol[key] = symbol
            sector_by_symbol[key] = sector

    overridden = 0
    added = 0
    for row in activity:
        key = _normalise_symbol(row["symbol"])
        if not key:
            continue
        # When bypass is disabled, keep a real sector so the normal sector gate applies.
        target_sector = (
            ACTIVITY_SECTOR
            if BYPASS_SECTOR_FILTER_FOR_ACTIVE_STOCKS
            else STOCK_SECTOR_MAP.get(f"{key}-EQ", "NIFTY 100")
        )
        if key not in sector_by_symbol:
            order.append(key)
            display_by_symbol[key] = row["symbol"]
            sector_by_symbol[key] = target_sector
            added += 1
        elif BYPASS_SECTOR_FILTER_FOR_ACTIVE_STOCKS:
            if sector_by_symbol[key] != ACTIVITY_SECTOR:
                overridden += 1
            sector_by_symbol[key] = ACTIVITY_SECTOR

    merged = [(display_by_symbol[key], sector_by_symbol[key]) for key in order]
    if logger:
        logger.info(
            f"Activity universe: +{added} stocks from {activity[0].get('source', 'activity')}, "
            f"{overridden} existing symbols switched to sector-bypass "
            f"(total {len(merged)})"
        )
    return merged


def _load_nse_cash_instruments(logger: Optional[logging.Logger] = None) -> List[Dict[str, str]]:
    """Load NSE cash-market EQ instruments from the local scrip master.

    Uses the cached Angel One scrip master (no extra network call). This is the
    authoritative instrument universe source available to this bot.
    """
    rows: List[Dict[str, Any]] = []
    for path in MASTER_JSON_CANDIDATES:
        if not path.exists():
            continue
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
            if isinstance(data, dict) and isinstance(data.get("rows"), list):
                rows = data["rows"]
            elif isinstance(data, list):
                rows = data
            if rows:
                if logger:
                    logger.info(f"Universe source: {path} ({len(rows)} rows)")
                break
        except Exception as exc:
            if logger:
                logger.warning(f"Failed reading scrip master {path}: {exc}")
    if not rows:
        return []

    out: List[Dict[str, str]] = []
    seen: Set[str] = set()
    for r in rows:
        if str(r.get("exch_seg") or "").upper() != "NSE":
            continue
        symbol = str(r.get("symbol") or "").strip().upper()
        if not symbol.endswith("-EQ"):
            continue
        # exclude suspended/illiquid series markers where present
        if str(r.get("expiry") or "").strip():
            continue
        token = str(r.get("token") or "").strip()
        name = str(r.get("name") or "").strip()
        if not token or token in seen:
            continue
        # basic invalid instrument guards
        if not name or name.upper() in {"", "NA"}:
            continue
        seen.add(token)
        out.append({"symbol": symbol, "token": token, "name": name, "exchange": "NSE"})
    if logger:
        logger.info(f"NSE cash EQ instruments available: {len(out)}")
    return out


def _quote_rel_volume(quote: Dict[str, Any]) -> Optional[float]:
    # Angel quote fields vary; use explicit ratio if present, else day volume / avg volume.
    for k in ("relVolume", "relativeVolume", "volumeRatio"):
        v = _quote_float(quote, k)
        if v is not None and v > 0:
            return v
    vol = _quote_float(quote, "tradeVolume", "totalTradedVolume", "volume")
    avg = _quote_float(quote, "avgVolume", "averageVolume", "avgDailyVolume")
    if vol and avg and avg > 0:
        return vol / avg
    return None


def _quote_spread_pct(quote: Dict[str, Any]) -> Optional[float]:
    bid = _quote_float(quote, "bestBidPrice", "bidPrice", "bp1")
    ask = _quote_float(quote, "bestAskPrice", "askPrice", "sp1")
    if bid and ask and bid > 0 and ask > 0 and ask >= bid:
        mid = (bid + ask) / 2.0
        return ((ask - bid) / mid) * 100.0 if mid > 0 else None
    return None



def _load_universe_candle_cache(
    logger: Optional[logging.Logger] = None,
) -> Dict[str, List[Any]]:
    """Load the offline candle cache used by the grid/comparison harnesses."""
    path = UNIVERSE_CACHE_PATH
    if not path.exists():
        if logger:
            logger.info(f"Universe cache not found at {path}")
        return {}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            if logger:
                logger.info(f"Universe cache: {len(data)} candle series from {path}")
            return data
    except Exception as exc:
        if logger:
            logger.warning(f"Failed reading universe cache {path}: {exc}")
    return {}


def _index_universe_candle_cache(
    cache: Dict[str, List[Any]],
) -> Dict[Tuple[str, str], List[Tuple[str, str, List[Any]]]]:
    """Map (token, interval) -> [(from_date, to_date, bars)] without network calls."""
    index: Dict[Tuple[str, str], List[Tuple[str, str, List[Any]]]] = {}
    for key, bars in cache.items():
        parts = str(key).split("|")
        if len(parts) != 4 or not isinstance(bars, list):
            continue
        token, interval, from_dt, to_dt = parts
        from_date, to_date = from_dt[:10], to_dt[:10]
        index.setdefault((token, interval), []).append((from_date, to_date, bars))
    return index


def _cached_bars_before(
    cache_index: Dict[Tuple[str, str], List[Tuple[str, str, List[Any]]]],
    token: str,
    interval: str,
    before_date: str,
) -> List[Any]:
    """Return the newest cached series that ends strictly before ``before_date``."""
    series = cache_index.get((str(token), interval), [])
    eligible = [item for item in series if item[1] < before_date]
    if not eligible:
        return []
    eligible.sort(key=lambda item: item[1])
    return list(eligible[-1][2])


def _cached_bars_on(
    cache_index: Dict[Tuple[str, str], List[Tuple[str, str, List[Any]]]],
    token: str,
    interval: str,
    on_date: str,
) -> List[Any]:
    """Return a cached series covering ``on_date`` (used only to confirm replay data)."""
    for from_date, to_date, bars in cache_index.get((str(token), interval), []):
        if from_date <= on_date <= to_date:
            return list(bars)
    return []


def _metrics_from_intraday_bars(
    bars: List[Any],
    *,
    fallback_volume: int = 0,
    fallback_turnover: float = 0.0,
    rel_vol: Optional[float] = None,
) -> Dict[str, Any]:
    bars = filter_regular_session_candles(bars or [])
    if not bars:
        return {}
    closes: List[float] = []
    highs: List[float] = []
    lows: List[float] = []
    volume = 0.0
    turnover = 0.0
    for bar in bars:
        try:
            h, l, c, v = float(bar[2]), float(bar[3]), float(bar[4]), float(bar[5])
        except (TypeError, ValueError, IndexError):
            continue
        closes.append(c)
        highs.append(h)
        lows.append(l)
        volume += max(v, 0.0)
        turnover += max(c, 0.0) * max(v, 0.0)
    if not closes:
        return {}
    last_close = closes[-1]
    vwap = compute_vwap(bars)
    vwap_strength = (
        ((last_close - vwap) / vwap) * 100.0 if vwap and vwap > 0 else None
    )
    prior_high = max(highs[:-6]) if len(highs) > 6 else max(highs[:-1] or highs)
    breakout_pct = (
        ((last_close - prior_high) / prior_high) * 100.0 if prior_high > 0 else 0.0
    )
    macd = compute_macd(closes)
    macd_state = "reject"
    if macd:
        if macd["macd"] > macd["signal"]:
            macd_state = "bullish"
        elif (
            macd["macd"] > macd["prev_macd"]
            and macd["histogram"] > macd["prev_histogram"]
        ):
            macd_state = "about_to_cross"
    return {
        "price": round(last_close, 4),
        "volume": int(volume) if volume > 0 else int(fallback_volume),
        "turnover": round(turnover if turnover > 0 else fallback_turnover, 2),
        "rel_vol": rel_vol,
        "pct_change": (
            ((last_close - closes[0]) / closes[0]) * 100.0 if closes[0] > 0 else 0.0
        ),
        "vwap_strength_pct": vwap_strength,
        "rsi": compute_rsi(closes),
        "macd_state": macd_state,
        "macd_hist": macd["histogram"] if macd else None,
        "macd_prev_hist": macd["prev_histogram"] if macd else None,
        "breakout_pct": breakout_pct,
    }


def _metrics_from_daily_bars(bars: List[Any], before_date: str) -> Dict[str, Any]:
    rows: List[Any] = []
    for bar in bars or []:
        try:
            if _parse_candle_dt(bar[0]).strftime("%Y-%m-%d") >= before_date:
                continue
        except Exception:
            pass
        rows.append(bar)
    rows = rows[-25:]
    if not rows:
        return {}
    closes = [float(b[4]) for b in rows]
    highs = [float(b[2]) for b in rows]
    volumes = [float(b[5]) for b in rows]
    last_close = closes[-1]
    last_vol = volumes[-1]
    prior_vols = [v for v in volumes[:-1] if v > 0]
    rel_vol = (last_vol / (sum(prior_vols) / len(prior_vols))) if prior_vols else None
    typical = (float(rows[-1][2]) + float(rows[-1][3]) + last_close) / 3.0
    vwap_strength = ((last_close - typical) / typical) * 100.0 if typical > 0 else None
    prior_high = max(highs[:-1]) if len(highs) > 1 else highs[-1]
    breakout_pct = (
        ((last_close - prior_high) / prior_high) * 100.0 if prior_high > 0 else 0.0
    )
    if len(closes) >= 2 and closes[-2] > 0:
        pct_change = ((last_close - closes[-2]) / closes[-2]) * 100.0
    else:
        pct_change = 0.0
    macd = compute_macd(closes)
    macd_state = "reject"
    if macd:
        if macd["macd"] > macd["signal"]:
            macd_state = "bullish"
        elif (
            macd["macd"] > macd["prev_macd"]
            and macd["histogram"] > macd["prev_histogram"]
        ):
            macd_state = "about_to_cross"
    return {
        "price": round(last_close, 4),
        "volume": int(last_vol),
        "turnover": round(last_close * last_vol, 2),
        "rel_vol": rel_vol,
        "pct_change": pct_change,
        "vwap_strength_pct": vwap_strength,
        "rsi": compute_rsi(closes),
        "macd_state": macd_state,
        "macd_hist": macd["histogram"] if macd else None,
        "macd_prev_hist": macd["prev_histogram"] if macd else None,
        "breakout_pct": breakout_pct,
        "vwap_source": "daily_proxy",
    }


def _metrics_from_cached_history(
    token: str,
    before_date: str,
    cache_index: Dict[Tuple[str, str], List[Tuple[str, str, List[Any]]]],
) -> Dict[str, Any]:
    daily = _cached_bars_before(cache_index, token, "ONE_DAY", before_date)
    daily_metrics = _metrics_from_daily_bars(daily, before_date) if daily else {}
    intraday = _cached_bars_before(cache_index, token, "FIVE_MINUTE", before_date)
    if intraday:
        metrics = _metrics_from_intraday_bars(
            intraday,
            fallback_volume=int(daily_metrics.get("volume") or 0),
            fallback_turnover=float(daily_metrics.get("turnover") or 0.0),
            rel_vol=daily_metrics.get("rel_vol"),
        )
        if metrics:
            metrics["vwap_source"] = "prior_session_5m"
            # Keep daily relative volume / breakout if the prior session alone
            # does not have enough bars for a stable comparison.
            if metrics.get("rel_vol") is None:
                metrics["rel_vol"] = daily_metrics.get("rel_vol")
            return metrics
    return daily_metrics


def _universe_component_score(value: float, full: float, strong: float, weak: float,
                              floor: float = 0.0) -> float:
    if value >= full:
        return 1.0
    if value >= strong:
        return 0.75
    if value >= weak:
        return 0.45
    if value >= floor:
        return 0.15
    return 0.0


def rank_universe_candidates(
    candidates: List[Dict[str, Any]],
    logger: Optional[logging.Logger] = None,
) -> List[Dict[str, Any]]:
    """Rank liquid candidates using the requested universe-stage factors.

    Missing indicators (for example RSI/MACD when only a quote is available)
    contribute zero rather than being fabricated. Prices and volumes still
    decide eligibility; this score only orders already-eligible names.
    """
    for cand in candidates:
        components: Dict[str, float] = {}

        rel = float(cand.get("rel_vol") or 0.0)
        components["rel_volume"] = UNIVERSE_W_REL_VOLUME * _universe_component_score(
            rel, 2.5, 1.5, 1.0, 0.5
        )

        mom = float(cand.get("pct_change") or 0.0)
        components["momentum"] = UNIVERSE_W_MOMENTUM * _universe_component_score(
            mom, 2.0, 1.0, 0.3, 0.0
        )

        vwap_strength = cand.get("vwap_strength_pct")
        vwap_score = 0.0
        if vwap_strength is not None:
            v = float(vwap_strength)
            if 0.0 <= v <= 1.5:
                vwap_score = 1.0
            elif 1.5 < v <= 3.0:
                vwap_score = 0.7
            elif 3.0 < v <= 5.0:
                vwap_score = 0.35
        components["vwap"] = UNIVERSE_W_VWAP * vwap_score

        rsi = cand.get("rsi")
        rsi_score = 0.0
        if rsi is not None:
            r = float(rsi)
            if 55 <= r <= 68:
                rsi_score = 1.0
            elif 50 <= r < 55 or 68 < r <= 72:
                rsi_score = 0.7
            elif 45 <= r < 50 or 72 < r <= 75:
                rsi_score = 0.35
        components["rsi"] = UNIVERSE_W_RSI * rsi_score

        macd_state = str(cand.get("macd_state") or "reject")
        if macd_state == "bullish":
            macd_score = 1.0
        elif macd_state == "about_to_cross":
            macd_score = 0.5
        else:
            macd_score = 0.0
        components["macd"] = UNIVERSE_W_MACD * macd_score

        breakout = float(cand.get("breakout_pct") or 0.0)
        components["breakout"] = UNIVERSE_W_BREAKOUT * _universe_component_score(
            breakout, 1.0, 0.5, 0.2, 0.0
        )

        sector_pct = float(cand.get("sector_pct") or 0.0)
        components["sector"] = UNIVERSE_W_SECTOR * _universe_component_score(
            sector_pct, 1.0, 0.3, 0.0, -0.3
        )

        cand["rank_components"] = {k: round(v, 2) for k, v in components.items()}
        cand["rank_score"] = round(sum(components.values()), 2)

    candidates.sort(
        key=lambda c: (
            float(c.get("rank_score") or 0.0),
            float(c.get("turnover") or 0.0),
            float(c.get("rel_vol") or 0.0),
            int(c.get("volume") or 0),
        ),
        reverse=True,
    )
    if logger and candidates:
        for row in candidates[: max(1, UNIVERSE_LOG_TOP_N)]:
            comps = row.get("rank_components", {})
            logger.info(
                f"  rank {row.get('symbol')}: score={row.get('rank_score')} "
                f"px={float(row.get('price') or 0):.2f} "
                f"relV={float(row.get('rel_vol') or 0):.2f} "
                f"mom={float(row.get('pct_change') or 0):+.2f}% "
                f"vwap={row.get('vwap_strength_pct')} "
                f"rsi={row.get('rsi')} macd={row.get('macd_state')} "
                f"brk={float(row.get('breakout_pct') or 0):+.2f}% "
                f"sec={float(row.get('sector_pct') or 0):+.2f}% "
                f"parts={comps}"
            )
    return candidates


def _quote_universe_metrics(quote: Dict[str, Any]) -> Dict[str, Any]:
    price = _quote_float(quote, "ltp", "lastTradedPrice") or 0.0
    prev_close = _quote_float(quote, "close", "prevClose")
    open_px = _quote_float(quote, "open", "dayOpen") or price
    high = _quote_float(quote, "high", "dayHigh") or price
    low = _quote_float(quote, "low", "dayLow") or price
    volume = int(
        _quote_float(quote, "tradeVolume", "totalTradedVolume", "volume") or 0
    )
    turnover = float(
        _quote_float(quote, "turnover", "totalTradedValue", "value") or 0.0
    )
    if turnover <= 0 and price > 0 and volume > 0:
        turnover = price * volume
    pct_change = _quote_float(quote, "percentChange", "pChange")
    if pct_change is None and prev_close and prev_close > 0:
        pct_change = ((price - prev_close) / prev_close) * 100.0
    vwap = _quote_float(quote, "avgPrice", "vwap", "averagePrice")
    if vwap is None and high > 0 and low > 0 and price > 0:
        vwap = (high + low + price) / 3.0
    vwap_strength = ((price - vwap) / vwap) * 100.0 if vwap and vwap > 0 else None
    ref = max(open_px or 0.0, prev_close or 0.0)
    breakout_pct = (
        max(0.0, ((price - ref) / ref) * 100.0) if ref > 0 and price > 0 else 0.0
    )
    return {
        "price": price,
        "volume": volume,
        "turnover": turnover,
        "rel_vol": _quote_rel_volume(quote),
        "spread_pct": _quote_spread_pct(quote),
        "pct_change": float(pct_change or 0.0),
        "vwap_strength_pct": vwap_strength,
        "breakout_pct": breakout_pct,
        "rsi": None,
        "macd_state": "reject",
        "vwap_source": "quote_or_proxy" if vwap else "none",
    }


def _sector_pcts_from_cache(
    cache_index: Dict[Tuple[str, str], List[Tuple[str, str, List[Any]]]],
    before_date: str,
) -> Dict[str, float]:
    out: Dict[str, float] = {}
    for idx_name, (_exch, idx_token) in INDEX_TOKEN_MAP.items():
        metrics = _metrics_from_cached_history(idx_token, before_date, cache_index)
        if metrics and metrics.get("pct_change") is not None:
            out[idx_name] = float(metrics["pct_change"])
    return out


def select_historical_universe(
    sim_date: str,
    logger: Optional[logging.Logger] = None,
) -> List[Tuple[str, str]]:
    """Select a past-date universe using only bars available before that date.

    Reads the offline candle cache (no live quotes), so a 2026-12-04 replay
    cannot select stocks using 2026-12-05 prices. Candidates must also have
    target-date 5-minute candles cached, which keeps the replay within the
    available historical data and API budget.
    """
    cache = _load_universe_candle_cache(logger)
    if not cache:
        return []
    cache_index = _index_universe_candle_cache(cache)
    instruments = _load_nse_cash_instruments(logger)
    by_token = {str(i.get("token")): i for i in instruments if i.get("token")}
    target_tokens: Set[str] = set()
    for (token, interval), series in cache_index.items():
        if interval != "FIVE_MINUTE":
            continue
        if any(from_date <= sim_date <= to_date for from_date, to_date, _ in series):
            target_tokens.add(token)

    if not target_tokens:
        if logger:
            logger.warning(
                f"Historical universe {sim_date}: no cached target-date 5-minute "
                "candles; refusing to select a universe without replay data."
            )
        return []

    sector_pcts = _sector_pcts_from_cache(cache_index, sim_date)
    rejects: Dict[str, int] = {}
    passed: List[Dict[str, Any]] = []

    for token, inst in by_token.items():
        if token not in target_tokens:
            rejects["no_target_candles"] = rejects.get("no_target_candles", 0) + 1
            continue
        metrics = _metrics_from_cached_history(token, sim_date, cache_index)
        if not metrics:
            rejects["no_prior_history"] = rejects.get("no_prior_history", 0) + 1
            continue
        symbol = str(inst.get("symbol") or "")
        price = float(metrics.get("price") or 0.0)
        volume = int(metrics.get("volume") or 0)
        turnover = float(metrics.get("turnover") or 0.0)
        rel_vol = metrics.get("rel_vol")
        if price <= 0:
            rejects["invalid_price"] = rejects.get("invalid_price", 0) + 1
            continue
        if not (MIN_PRICE <= price <= MAX_PRICE):
            rejects["price_out_of_range"] = rejects.get("price_out_of_range", 0) + 1
            continue
        if volume < MIN_VOLUME:
            rejects["low_volume"] = rejects.get("low_volume", 0) + 1
            continue
        if turnover < MIN_TURNOVER:
            rejects["low_turnover"] = rejects.get("low_turnover", 0) + 1
            continue
        if MIN_RELATIVE_VOLUME > 0 and (
            rel_vol is None or float(rel_vol) < MIN_RELATIVE_VOLUME
        ):
            rejects["low_relative_volume"] = rejects.get("low_relative_volume", 0) + 1
            continue
        sector = STOCK_SECTOR_MAP.get(symbol, "NIFTY 100")
        passed.append({
            "symbol": symbol,
            "sector": sector,
            "price": price,
            "volume": volume,
            "turnover": turnover,
            "rel_vol": rel_vol,
            "spread_pct": None,
            "pct_change": metrics.get("pct_change"),
            "vwap_strength_pct": metrics.get("vwap_strength_pct"),
            "rsi": metrics.get("rsi"),
            "macd_state": metrics.get("macd_state"),
            "breakout_pct": metrics.get("breakout_pct"),
            "sector_pct": sector_pcts.get(sector, 0.0),
            "source": metrics.get("vwap_source", "cache"),
        })

    ranked = rank_universe_candidates(passed, logger)
    selected = ranked[: max(1, MAX_UNIVERSE_SIZE)]
    if logger:
        logger.info(
            f"Historical universe {sim_date}: nse_instruments={len(by_token)} "
            f"cached_five_min={len(target_tokens)} passed_liquidity={len(passed)} "
            f"selected={len(selected)} max={MAX_UNIVERSE_SIZE} "
            f"prev_sessions={len(sector_pcts)} sectors"
        )
        if rejects:
            logger.info(
                "Historical universe rejects: "
                + ", ".join(
                    f"{k}={v}"
                    for k, v in sorted(rejects.items(), key=lambda x: -x[1])[:12]
                )
            )
        if len(selected) < MAX_UNIVERSE_SIZE:
            logger.info(
                f"Selected {len(selected)} eligible names (< MAX_UNIVERSE_SIZE); "
                "quota is not filled with ineligible stocks."
            )
    return [(r["symbol"], r["sector"]) for r in selected]


def fetch_high_volume_from_angel(
    smart_api: Any,
    logger: Optional[logging.Logger] = None,
) -> List[Tuple[str, str, float, int]]:  # (symbol, sector, price, volume)
    """Build a dynamic NSE cash universe from direct Angel market quotes.

    Root-cause note (investigated): the old implementation scanned only
    ``STOCK_SECTOR_MAP`` (30 symbols) and then took ``PREOPEN_TOP_STOCKS`` (30)
    after filters, which produced the observed ~23-stock universe. It was NOT an
    Angel API page limit. This version scans NSE EQ instruments from the scrip
    master and applies configurable liquidity/price filters.
    """
    if smart_api is None or not (USE_ANGEL_FOR_HOURLY_REFRESH or USE_DIRECT_MARKET_DATA):
        if logger:
            logger.info("Angel One universe disabled or not available")
        return []

    try:
        instruments = _load_nse_cash_instruments(logger)
        total_nse = len(instruments)
        if UNIVERSE_MAX_INSTRUMENTS_SCAN > 0:
            instruments = instruments[:UNIVERSE_MAX_INSTRUMENTS_SCAN]
        if not instruments:
            # fallback to configured map
            instruments = [{"symbol": s, "token": t, "name": s, "exchange": e}
                           for s, (e, t) in load_symbol_tokens(list(STOCK_SECTOR_MAP.keys()), logger=logger).items()]
            if logger:
                logger.warning(f"Scrip master unavailable; falling back to STOCK_SECTOR_MAP ({len(instruments)} symbols)")

        index_tokens = [idx_token for _exch, idx_token in INDEX_TOKEN_MAP.values()]
        index_token_to_name = {
            str(idx_token): idx_name
            for idx_name, (_exch, idx_token) in INDEX_TOKEN_MAP.items()
        }
        exchange_tokens = {
            "NSE": [i["token"] for i in instruments if i.get("token")] + index_tokens
        }
        # fetch_market_quotes batches by QUOTE_BATCH_SIZE; temporarily honor universe batch size
        global QUOTE_BATCH_SIZE
        old_batch = QUOTE_BATCH_SIZE
        QUOTE_BATCH_SIZE = max(1, min(50, UNIVERSE_QUOTE_BATCH_SIZE))
        try:
            quotes = fetch_market_quotes(smart_api, exchange_tokens, logger)
        finally:
            QUOTE_BATCH_SIZE = old_batch

        # Live sector momentum comes from the index quotes in the same batch.
        sector_pcts: Dict[str, float] = {}
        for token, name in index_token_to_name.items():
            q = quotes.get(token)
            if not q:
                continue
            sector_pcts[name] = _quote_universe_metrics(q)["pct_change"]

        # If prior-session candles are cached, use them for real RSI/MACD values.
        # This never uses today's later bars; it is previous-session context.
        cache_index: Dict[Tuple[str, str], List[Tuple[str, str, List[Any]]]] = {}
        try:
            today_str = datetime.now(IST).strftime("%Y-%m-%d")
            cached = _load_universe_candle_cache(logger)
            if cached:
                cache_index = _index_universe_candle_cache(cached)
        except Exception:
            cache_index = {}
        if not sector_pcts and cache_index:
            today_str = datetime.now(IST).strftime("%Y-%m-%d")
            sector_pcts.update(_sector_pcts_from_cache(cache_index, today_str))

        rejects: Dict[str, int] = {}
        passed: List[Dict[str, Any]] = []
        indicator_coverage = 0
        for inst in instruments:
            token = str(inst.get("token") or "")
            q = quotes.get(token)
            if not q:
                rejects["no_quote"] = rejects.get("no_quote", 0) + 1
                continue
            symbol = str(inst["symbol"])
            metrics = _quote_universe_metrics(q)
            if cache_index:
                prev = _metrics_from_cached_history(
                    token, datetime.now(IST).strftime("%Y-%m-%d"), cache_index
                )
                if prev:
                    if metrics.get("rsi") is None:
                        metrics["rsi"] = prev.get("rsi")
                    if metrics.get("macd_state") in (None, "reject"):
                        metrics["macd_state"] = prev.get("macd_state", "reject")
                    if metrics.get("rel_vol") is None:
                        metrics["rel_vol"] = prev.get("rel_vol")
                    if not metrics.get("breakout_pct"):
                        metrics["breakout_pct"] = prev.get("breakout_pct")
                    if prev.get("rsi") is not None and prev.get("macd_state"):
                        indicator_coverage += 1

            price = float(metrics.get("price") or 0.0)
            volume = int(metrics.get("volume") or 0)
            turnover = float(metrics.get("turnover") or 0.0)
            rel_vol = metrics.get("rel_vol")
            spread_pct = metrics.get("spread_pct")

            if price <= 0:
                rejects["invalid_price"] = rejects.get("invalid_price", 0) + 1; continue
            if not (MIN_PRICE <= price <= MAX_PRICE):
                rejects["price_out_of_range"] = rejects.get("price_out_of_range", 0) + 1; continue
            if volume < MIN_VOLUME:
                rejects["low_volume"] = rejects.get("low_volume", 0) + 1; continue
            if turnover < MIN_TURNOVER:
                rejects["low_turnover"] = rejects.get("low_turnover", 0) + 1; continue
            if MIN_RELATIVE_VOLUME > 0 and (rel_vol is None or rel_vol < MIN_RELATIVE_VOLUME):
                rejects["low_relative_volume"] = rejects.get("low_relative_volume", 0) + 1; continue
            if spread_pct is not None and spread_pct > MAX_SPREAD_PCT:
                rejects["wide_spread"] = rejects.get("wide_spread", 0) + 1; continue

            sector = STOCK_SECTOR_MAP.get(symbol, "NIFTY 100")
            passed.append({
                "symbol": symbol,
                "sector": sector,
                "price": price,
                "volume": volume,
                "turnover": turnover,
                "rel_vol": rel_vol,
                "spread_pct": spread_pct,
                "pct_change": metrics.get("pct_change"),
                "vwap_strength_pct": metrics.get("vwap_strength_pct"),
                "rsi": metrics.get("rsi"),
                "macd_state": metrics.get("macd_state"),
                "breakout_pct": metrics.get("breakout_pct"),
                "sector_pct": sector_pcts.get(sector, 0.0),
                "source": metrics.get("vwap_source", "quote"),
            })

        ranked = rank_universe_candidates(passed, logger)
        limit = max(1, MAX_UNIVERSE_SIZE)
        selected = ranked[:limit]

        if logger:
            logger.info(
                f"Universe filter: nse_instruments={total_nse} scanned={len(instruments)} "
                f"quotes={len(quotes)} passed_liquidity={len(passed)} selected={len(selected)} "
                f"max={MAX_UNIVERSE_SIZE} indicator_coverage={indicator_coverage}"
            )
            if rejects:
                logger.info("Universe rejects: " + ", ".join(f"{k}={v}" for k,v in sorted(rejects.items(), key=lambda x:-x[1])[:12]))
            logger.info(
                "Selected universe: "
                + ", ".join(str(r["symbol"]) for r in selected)
            )
            if len(selected) < MAX_UNIVERSE_SIZE:
                logger.info(
                    f"Selected {len(selected)} eligible names (< MAX_UNIVERSE_SIZE); "
                    "quota is not filled with ineligible stocks."
                )

        return [(r["symbol"], r["sector"], r["price"], r["volume"]) for r in selected]

    except Exception as exc:
        if logger:
            logger.error(f"Failed to fetch from Angel One API: {exc}")
        return []


# Daily cache of the pre-open snapshot so hourly universe refreshes do not
# re-download (and re-wait for) the same morning data.
_PREOPEN_CACHE: Dict[str, Any] = {"date": None, "universe": []}


def _preopen_universe(
    logger: Optional[logging.Logger] = None,
    max_wait_sec: Optional[int] = None,
) -> List[Tuple[str, str]]:
    """Return today's filtered NSE pre-open top-volume universe (cached per day)."""
    today = datetime.now(IST).strftime("%Y-%m-%d")
    if _PREOPEN_CACHE.get("date") == today:
        return list(_PREOPEN_CACHE.get("universe") or [])

    wait_sec = NSE_PREOPEN_WAIT_MAX_SEC if max_wait_sec is None else int(max_wait_sec)
    nse_stocks = download_preopen_from_nse(
        logger,
        wait_for_today=NSE_PREOPEN_REQUIRE_TODAY,
        max_wait_sec=wait_sec,
    )
    if not nse_stocks:
        return []

    stocks: List[Tuple[str, float, int]] = []
    for stock in nse_stocks:
        price = stock.get("price") or 0
        volume = int(stock.get("volume") or 0)
        if PREOPEN_MIN_PRICE <= price <= PREOPEN_MAX_PRICE and volume >= PREOPEN_MIN_VOLUME:
            stocks.append((stock.get("symbol"), float(price), volume))
    stocks.sort(key=lambda x: x[2], reverse=True)

    universe: List[Tuple[str, str]] = []
    for symbol, price, volume in stocks[:PREOPEN_TOP_STOCKS]:
        sector = STOCK_SECTOR_MAP.get(f"{symbol}-EQ", "NIFTY 100")
        universe.append((symbol, sector))
    if logger:
        logger.info(
            f"Pre-open: loaded {len(universe)} top stocks from NSE pre-open API "
            f"(price ₹{PREOPEN_MIN_PRICE:.0f}-{PREOPEN_MAX_PRICE:.0f}, min_volume {PREOPEN_MIN_VOLUME:,})"
        )
    _PREOPEN_CACHE["date"] = today
    _PREOPEN_CACHE["universe"] = list(universe)
    return universe


def load_preopen_data(
    logger: Optional[logging.Logger] = None,
    smart_api: Any = None,
    use_angel_api: bool = False,
) -> List[Tuple[str, str]]:
    """Select base universe.

    Sources are combined:
      1) Direct Angel market-data quotes when enabled/available.
      2) NSE pre-open top-volume list when USE_NSE_PREOPEN=true (default in .env).
      3) Hardcoded STOCK_SECTOR_MAP only when both sources are unavailable.
    """
    angel_universe: List[Tuple[str, str]] = []
    if (use_angel_api or USE_DIRECT_MARKET_DATA) and smart_api is not None:
        angel_stocks = fetch_high_volume_from_angel(smart_api, logger)
        if angel_stocks:
            angel_universe = [(symbol, sector) for symbol, sector, _, _ in angel_stocks]
            if logger:
                logger.info(
                    f"Universe: {len(angel_universe)} stocks from direct Angel market data "
                    f"(price ₹{MIN_PRICE:.0f}-{MAX_PRICE:.0f}, min_volume {MIN_VOLUME:,}, "
                    f"min_turnover ₹{MIN_TURNOVER:,.0f}, max {MAX_UNIVERSE_SIZE})"
                )
        elif logger:
            logger.warning("Direct Angel market-data universe unavailable")

    preopen_universe: List[Tuple[str, str]] = []
    if USE_NSE_PREOPEN:
        # Never stall startup for long when an Angel universe is already available,
        # but wait out a collection close that is only a few minutes away.
        if not angel_universe:
            wait_cap = NSE_PREOPEN_WAIT_MAX_SEC
        else:
            now_ist = datetime.now(IST)
            close_dt = datetime.combine(
                now_ist.date(), NSE_PREOPEN_COLLECTION_CLOSE, tzinfo=IST
            )
            until_close = (close_dt - now_ist).total_seconds()
            if 0 < until_close <= 600:
                wait_cap = int(until_close) + 15
            else:
                wait_cap = min(90, NSE_PREOPEN_WAIT_MAX_SEC)
        preopen_universe = _preopen_universe(logger, max_wait_sec=wait_cap)
        if logger and not preopen_universe:
            logger.warning(
                "NSE pre-open API unavailable/stale for today; continuing without pre-open names."
            )

    if angel_universe or preopen_universe:
        merged: List[Tuple[str, str]] = []
        seen = set()
        for symbol, sector in angel_universe + preopen_universe:
            key = _normalise_symbol(symbol)
            if not key or key in seen:
                continue
            seen.add(key)
            merged.append((symbol, sector))
        if logger and angel_universe and preopen_universe:
            logger.info(
                f"Universe: combined {len(angel_universe)} Angel market-data + "
                f"{len(preopen_universe)} pre-open stocks -> {len(merged)} unique"
            )
        return merged

    if logger:
        logger.info("Using configured STOCK_SECTOR_MAP universe (market data and pre-open unavailable)")
    return [(sym, sector) for sym, sector in STOCK_SECTOR_MAP.items()]


def select_base_universe(
    smart_api: Any = None,
    logger: Optional[logging.Logger] = None,
    use_angel_api: bool = False,
) -> List[Tuple[str, str]]:
    """Return only the NSE pre-open / Angel high-volume base universe."""
    return load_preopen_data(logger=logger, smart_api=smart_api, use_angel_api=use_angel_api)


def select_universe(
    smart_api: Any = None,
    logger: Optional[logging.Logger] = None,
    use_angel_api: bool = False,
    include_activity: bool = True,
) -> List[Tuple[str, str]]:
    """Return the trading universe: base NSE stocks plus live activity stocks."""
    universe = select_base_universe(
        smart_api=smart_api, logger=logger, use_angel_api=use_angel_api
    )
    if not universe or not include_activity:
        return universe
    return merge_activity_universe(universe, logger=logger, smart_api=smart_api)


def login_smartapi(logger: logging.Logger) -> Tuple[Optional[Any], str, Dict[str, str]]:
    """Authenticate with SmartApi using .env or environment variables.

    Returns (smart_api, client_code, auth) where auth contains jwt/feed/api tokens
    needed for SmartWebSocketV2 live streaming.
    """
    load_env_file(logger=logger)
    api_key = os.getenv("SMARTAPI_API_KEY", "").strip()
    client_code = os.getenv("SMARTAPI_CLIENT_CODE", "").strip()
    mpin = os.getenv("SMARTAPI_MPIN", "").strip()
    totp_secret = os.getenv("SMARTAPI_TOTP_SECRET", "").strip()

    if SmartConnect is None or not (api_key and client_code and mpin):
        logger.info(
            "SmartApi credentials/SDK not set in env; running in stand-by/dry mode."
        )
        return None, client_code or "OFFLINE", {}

    if not totp_secret:
        raise RuntimeError(
            "SMARTAPI_TOTP_SECRET is missing. SmartAPI login requires a valid TOTP secret."
        )

    obj = SmartConnect(api_key=api_key)
    try:
        import pyotp  # type: ignore

        # Normalise common copy/paste issues (spaces, lower-case, missing padding).
        clean_secret = totp_secret.replace(" ", "").strip().upper()
        clean_secret += "=" * ((-len(clean_secret)) % 8)
        totp = pyotp.TOTP(clean_secret).now()
    except Exception as exc:
        raise RuntimeError(
            f"Could not generate TOTP from SMARTAPI_TOTP_SECRET: {exc}. "
            "Check that the secret is a valid base32 string (A-Z, 2-7)."
        ) from exc

    try:
        session = obj.generateSession(client_code, mpin, totp)
    except Exception as exc:
        raise RuntimeError(f"SmartApi login failed: {exc}") from exc

    if not (isinstance(session, dict) and str(session.get("status")).lower() == "true"):
        raise RuntimeError(f"SmartApi login failed: {session}")

    data = session.get("data") or {}
    jwt_token = str(data.get("jwtToken") or "").strip()
    feed_token = ""
    try:
        # Per SmartAPI guidelines: fetch feed token from API after login.
        feed_token = str(obj.getfeedToken() or "").strip()
    except Exception as exc:
        logger.warning(f"getfeedToken() failed (will try session feedToken): {exc}")
    if not feed_token:
        feed_token = str(data.get("feedToken") or data.get("feedtoken") or "").strip()

    auth = {
        "api_key": api_key,
        "client_code": client_code,
        "jwt_token": jwt_token,
        "feed_token": feed_token,
    }
    logger.info(
        f"Logged in as {client_code} (jwt={'yes' if jwt_token else 'no'}, feed={'yes' if feed_token else 'no'})"
    )
    return obj, client_code, auth


def fetch_ltp_safe(
    smart_api: Any,
    exchange: str,
    symbol: str,
    token: str,
    logger: logging.Logger,
) -> Optional[float]:
    if smart_api is None or not token:
        return None
    try:
        resp = smart_api.ltpData(exchange, symbol, token)
        if isinstance(resp, dict) and resp.get("status") is True:
            ltp = (resp.get("data") or {}).get("ltp")
            if ltp is not None:
                return float(ltp)
    except Exception as exc:
        logger.debug(f"ltpData error for {symbol}: {exc}")
    return None


def _as_float(value: Any) -> Optional[float]:
    try:
        if value is None or value == "":
            return None
        return float(value)
    except (TypeError, ValueError):
        return None


def _quote_float(quote: Optional[Dict[str, Any]], *names: str) -> Optional[float]:
    if not isinstance(quote, dict):
        return None
    for name in names:
        value = _as_float(quote.get(name))
        if value is not None:
            return value
    return None


def fetch_market_quotes(
    smart_api: Any,
    exchange_tokens: Dict[str, List[str]],
    logger: logging.Logger,
    mode: str = "FULL",
    batch_size: int = QUOTE_BATCH_SIZE,
    batch_interval_sec: float = 0.0,
) -> Dict[str, Dict[str, Any]]:
    """Fetch quotes for many tokens using one endpoint call per 50 tokens.

    The quote endpoint is far more generous than historical candles
    (10/sec, 500/min), so it is used to pre-screen before spending a candle call.
    Returns {symboltoken: quote}.
    """
    if smart_api is None or not hasattr(smart_api, "getMarketData"):
        return {}

    quotes: Dict[str, Dict[str, Any]] = {}
    started = time.monotonic()
    call_count = 0
    for exchange, tokens in exchange_tokens.items():
        unique_tokens = list(dict.fromkeys(str(tok) for tok in tokens if tok))
        for start in range(0, len(unique_tokens), max(1, batch_size)):
            chunk = unique_tokens[start : start + batch_size]
            if not chunk:
                continue
            try:
                _api_gate.wait()
                resp = smart_api.getMarketData(mode, {exchange: chunk})
            except Exception as exc:
                logger.warning(f"getMarketData failed for {exchange} ({len(chunk)} tokens): {exc}")
                continue

            call_count += 1
            if not (isinstance(resp, dict) and str(resp.get("status")).lower() == "true"):
                logger.warning(f"getMarketData non-ok for {exchange}: {resp}")
                continue

            data = resp.get("data") or {}
            if isinstance(data, dict):
                fetched = data.get("fetched") or []
            elif isinstance(data, list):
                fetched = data
            else:
                fetched = []

            for item in fetched:
                if not isinstance(item, dict):
                    continue
                token = str(item.get("symbolToken") or item.get("symboltoken") or "").strip()
                if token:
                    quotes[token] = item

            if batch_interval_sec > 0 and start + batch_size < len(unique_tokens):
                time.sleep(batch_interval_sec)
    if call_count > 1:
        logger.info(
            f"Quote scan: {len(quotes)} quotes from {call_count} calls "
            f"in {time.monotonic() - started:.1f}s"
        )
    return quotes


def compute_sector_pcts_from_quotes(
    quotes: Dict[str, Dict[str, Any]],
    active_sectors: set,
) -> Dict[str, float]:
    """Derive sector day-move from batch quotes.

    Prefer previous close -> LTP (actual intraday sector strength). Fall back
    to open -> LTP when prev-close is unavailable.
    """
    sector_pcts: Dict[str, float] = {}
    for idx_name, (_exch, idx_token) in INDEX_TOKEN_MAP.items():
        if idx_name not in active_sectors:
            continue
        quote = quotes.get(str(idx_token))
        ltp = _quote_float(quote, "ltp")
        prev_close = _quote_float(quote, "close")
        open_px = _quote_float(quote, "open")
        base = prev_close if prev_close and prev_close > 0 else open_px
        if base and ltp and base > 0:
            sector_pcts[idx_name] = round(_compute_pct_change(base, ltp), 2)
    return sector_pcts


_NSE_EQUITY_POOL_CACHE: Optional[Tuple[str, float, List[Tuple[str, str]]]] = None


def load_nse_equity_pool(
    max_symbols: Optional[int] = None,
) -> List[Tuple[str, str]]:
    """Return (normalised symbol, token) for all NSE equity scrips.

    Uses the Angel scrip master JSON (or the bundled CSV as a fallback) and
    caches the result until the source file changes. ETFs/index trackers are
    excluded because they have no meaningful sector/momentum behaviour.
    """
    global _NSE_EQUITY_POOL_CACHE

    json_path = next((p for p in MASTER_JSON_CANDIDATES if p.exists()), None)
    csv_path = next((p for p in MASTER_CSV_CANDIDATES if p.exists()), None)
    source_path = json_path or csv_path
    if source_path is None:
        return []

    try:
        mtime = source_path.stat().st_mtime
    except OSError:
        mtime = 0.0
    cache = _NSE_EQUITY_POOL_CACHE
    if cache is not None and cache[0] == str(source_path) and cache[1] == mtime:
        pool = list(cache[2])
        return pool[:max_symbols] if max_symbols else pool

    pool: List[Tuple[str, str]] = []
    seen: Set[str] = set()
    try:
        if json_path is not None:
            data = json.loads(json_path.read_text(encoding="utf-8"))
            rows = data.get("rows", data) if isinstance(data, dict) else data
            for row in rows or []:
                if not isinstance(row, dict):
                    continue
                if str(row.get("exch_seg") or "").strip().upper() != "NSE":
                    continue
                raw_symbol = str(row.get("symbol") or "").strip().upper()
                token = str(row.get("token") or "").strip()
                instrument = str(row.get("instrumenttype") or "").strip().upper()
                name = str(row.get("name") or "").upper()
                if not raw_symbol.endswith("-EQ") or not token or instrument:
                    continue
                if _looks_like_etf(raw_symbol, name):
                    continue
                base = _normalise_symbol(raw_symbol)
                if not base or base in seen:
                    continue
                seen.add(base)
                pool.append((base, token))
                ORDER_SYMBOLS.setdefault(base, raw_symbol)
        elif csv_path is not None:
            with csv_path.open("r", encoding="utf-8", newline="") as f:
                for row in csv.DictReader(f):
                    if str(row.get("exch_seg") or "").strip().upper() != "NSE":
                        continue
                    raw_symbol = str(row.get("symbol") or "").strip().upper()
                    token = str(row.get("token") or "").strip()
                    if not raw_symbol.endswith("-EQ") or not token:
                        continue
                    if _looks_like_etf(raw_symbol):
                        continue
                    base = _normalise_symbol(raw_symbol)
                    if not base or base in seen:
                        continue
                    seen.add(base)
                    pool.append((base, token))
                    ORDER_SYMBOLS.setdefault(base, raw_symbol)
    except Exception:
        return []

    _NSE_EQUITY_POOL_CACHE = (str(source_path), mtime, list(pool))
    return pool[:max_symbols] if max_symbols else pool


def fetch_live_activity_from_angel(
    smart_api: Any,
    logger: Optional[logging.Logger] = None,
    top_n: Optional[int] = None,
    pool_limit: Optional[int] = None,
) -> List[Dict[str, Any]]:
    """Rank the live NSE equity pool by SmartAPI turnover.

    This is the real-time replacement for scraped activity lists: one batch
    quote scan over the scrip-master equity pool, ranked by traded value
    (LTP x cumulative volume) with intraday change as tie-breaker.
    """
    if smart_api is None or not hasattr(smart_api, "getMarketData"):
        return []

    pool = load_nse_equity_pool(
        max_symbols=pool_limit if pool_limit is not None else LIVE_ACTIVITY_MAX_POOL
    )
    if not pool:
        return []

    symbols = [symbol for symbol, _token in pool]
    token_by_symbol = dict(pool)
    started = time.monotonic()
    quotes = fetch_market_quotes(
        smart_api,
        {"NSE": [token for _symbol, token in pool]},
        logger or logging.getLogger("mis"),
        mode="FULL",
        batch_size=QUOTE_BATCH_SIZE,
        batch_interval_sec=LIVE_ACTIVITY_BATCH_SLEEP_SEC,
    )
    if not quotes:
        if logger:
            logger.warning("Live activity scan: no quotes returned")
        return []

    rows: List[Dict[str, Any]] = []
    for symbol in symbols:
        token = token_by_symbol.get(symbol)
        quote = quotes.get(str(token)) if token else None
        if not isinstance(quote, dict):
            continue
        ltp = _quote_float(quote, "ltp")
        prev_close = _quote_float(quote, "close")
        open_px = _quote_float(quote, "open")
        high = _quote_float(quote, "high")
        low = _quote_float(quote, "low")
        volume = int(
            _quote_float(quote, "tradeVolume", "totalTradedVolume", "volume") or 0
        )
        if not ltp or ltp <= 0 or volume <= 0:
            continue
        if not (PREOPEN_MIN_PRICE <= ltp <= PREOPEN_MAX_PRICE):
            continue
        if volume < PREOPEN_MIN_VOLUME:
            continue
        turnover = ltp * volume
        if turnover < LIVE_ACTIVITY_MIN_TURNOVER_INR:
            continue
        pct_change = (
            _compute_pct_change(prev_close, ltp) if prev_close and prev_close > 0 else 0.0
        )
        gap_pct = (
            _compute_pct_change(prev_close, open_px)
            if prev_close and prev_close > 0 and open_px
            else 0.0
        )
        rows.append(
            {
                "symbol": symbol,
                "name": str(quote.get("tradingSymbol") or symbol),
                "price": round(ltp, 2),
                "prev_close": prev_close,
                "open": open_px,
                "high": high,
                "low": low,
                "pct_change": round(pct_change, 2),
                "gap_pct": round(gap_pct, 2),
                "volume": volume,
                "turnover_inr": turnover,
                "value_cr": round(turnover / 1e7, 2),
                "vol_multiplier": 0.0,
                "source": "angel_live",
            }
        )

    rows.sort(
        key=lambda row: (row["turnover_inr"], abs(row["pct_change"])),
        reverse=True,
    )
    limit = LIVE_ACTIVITY_TOP_STOCKS if top_n is None else top_n
    result = rows[: max(0, limit)]
    if logger:
        logger.info(
            f"Live activity scan: quoted={len(quotes)}/{len(pool)} liquid={len(rows)} "
            f"selected={len(result)} in {time.monotonic() - started:.1f}s"
        )
        for row in result[:3]:
            logger.info(
                f"  live activity {row['symbol']}: "
                f"₹{row['value_cr']:.1f}cr {row['pct_change']:+.2f}%"
            )
    return result


def get_activity_rows(
    smart_api: Any = None,
    logger: Optional[logging.Logger] = None,
    source: Optional[str] = None,
) -> List[Dict[str, Any]]:
    """Return activity rows from configured sources.

    Includes Angel live turnover + Moneycontrol activity (existing behaviour)
    and also merges NSE Top Gainers/Losers so big movers are considered.
    """
    rows: List[Dict[str, Any]] = []
    if not USE_ACTIVITY_UNIVERSE:
        return rows
    chosen = (source or LIVE_ACTIVITY_SOURCE or "angel").strip().lower()
    if chosen not in ("angel", "live", "smartapi", "both", "moneycontrol", "mc", "website"):
        chosen = "moneycontrol"

    def _merge(extra: List[Dict[str, Any]]) -> None:
        seen = {_normalise_symbol(r.get("symbol")) for r in rows}
        for r in extra or []:
            k = _normalise_symbol(r.get("symbol"))
            if k and k not in seen:
                rows.append(r)
                seen.add(k)

    if chosen in ("angel", "live", "smartapi", "both") and smart_api is not None:
        angel_rows = fetch_live_activity_from_angel(smart_api, logger)
        if angel_rows:
            _merge(angel_rows)
        elif logger:
            logger.warning("Live Angel activity scan empty; falling back to Moneycontrol")

    if chosen in ("moneycontrol", "mc", "website", "both", "angel", "live", "smartapi"):
        _merge(fetch_moneycontrol_active_stocks(logger))

    # Always add NSE gainers/losers movers (filtered by the same price/volume gates).
    if USE_NSE_MOVERS_UNIVERSE:
        _merge(fetch_nse_movers(logger))

    # Merge high-momentum POSITIVE deal stocks from scanner.py & email report once per day.
    # Rule: only positive news is used alongside pre-open; negative is ignored.
    try:
        import scanner as _news_scanner
        _report, _news_rows = _news_scanner.get_intraday_signals(min_score=7, include_negative=False)
        _news_rows = [r for r in (_news_rows or []) if str(r.get("bias", "")).upper() == "BUY"]
        if _news_rows:
            _merge(_news_rows)
            if logger:
                logger.info(
                    f"News scanner: merged {len(_news_rows)} POSITIVE deal stocks into activity universe "
                    f"(negative news ignored)"
                )
            if _email_reporting_configured() and EMAIL_TO:
                import smtplib as _smtplib
                from email.message import EmailMessage as _EmailMessage
                _today_key = datetime.now(IST).strftime("%Y-%m-%d")
                _flag_file = f"/data/data/com.termux/files/usr/tmp/news_mail_sent_{_today_key}.flag"
                if not os.path.exists(_flag_file):
                    _msg = _EmailMessage()
                    _msg["Subject"] = f"NSE/BSE Intraday Momentum Signals ({_today_key})"
                    _msg["From"] = EMAIL_SMTP_USER
                    _msg["To"] = EMAIL_TO
                    _msg.set_content(_report)
                    with _smtplib.SMTP(EMAIL_SMTP_HOST, EMAIL_SMTP_PORT, timeout=EMAIL_TIMEOUT_SEC) as _srv:
                        _srv.ehlo()
                        _srv.starttls()
                        _srv.ehlo()
                        _srv.login(EMAIL_SMTP_USER, EMAIL_SMTP_APP_PASSWORD)
                        _srv.send_message(_msg)
                    open(_flag_file, "w").close()
                    if logger:
                        logger.info(f"[EMAIL] Intraday news signals emailed to {EMAIL_TO}")
    except Exception as _e:
        if logger:
            logger.warning(f"News scanner skipped: {_e}")

    return rows


def _wait_out_short_cooldown(candle_fetcher: PacedCandleFetcher) -> bool:
    """Sleep through a short cooldown; return False when it is too long to wait."""
    if not candle_fetcher.is_in_cooldown():
        return True
    left = candle_fetcher.cooldown_remaining_sec()
    if left > CANDLE_INLINE_WAIT_MAX_SEC:
        return False
    time.sleep(max(1.0, left + 1.0))
    return True


def _defer_candle_symbols(items: List[Any]) -> int:
    """Re-queue candidates whose candle fetch was throttled for the next bucket."""
    added = 0
    known = {_normalise_symbol(sym) for sym in _candle_deferred}
    for item in items:
        symbol = item.get("symbol") if isinstance(item, dict) else item
        key = _normalise_symbol(symbol)
        if not key or key in known:
            continue
        _candle_deferred.append(key)
        known.add(key)
        added += 1
    return added


def rank_candle_candidates(
    universe: List[Tuple[str, str]],
    stock_tokens: Dict[str, Tuple[str, str]],
    quotes: Dict[str, Dict[str, Any]],
    sector_pcts: Dict[str, float],
    state: DailyTradeState,
    max_candidates: int,
    priority_symbols: Optional[Set[str]] = None,
) -> Tuple[List[Dict[str, Any]], Dict[str, int]]:
    """Pre-screen with cheap quote data, then rank before spending candle quota.

    ``priority_symbols`` are symbols deferred by an earlier rate-limit cooldown;
    they sort first so no candidate is starved by the same top-ranked names.
    """
    ranked: List[Dict[str, Any]] = []
    skips: Dict[str, int] = {}
    priority = {_normalise_symbol(s) for s in (priority_symbols or set())}

    def skip(reason: str) -> None:
        skips[reason] = skips.get(reason, 0) + 1

    for symbol, sector in universe:
        max_entries_sym = _max_entries_for_symbol()
        if max_entries_sym > 0 and _symbol_entries_today(state, symbol) >= max_entries_sym:
            skip("max_symbol_entries_day")
            continue
        allowed, gate_reason = state.can_open_symbol(symbol)
        if not allowed:
            skip(gate_reason)
            continue

        exch_tok = stock_tokens.get(symbol)
        if not exch_tok:
            skip("missing_stock_token")
            continue

        is_momentum = _is_momentum_sector(sector)
        if is_momentum:
            # High-activity stocks ignore only the sector-move gate.
            sector_pct = sector_pcts.get(sector, 0.0)
        else:
            if sector not in sector_pcts:
                skip("sector_candles_unavailable")
                continue
            sector_pct = sector_pcts[sector]
            if sector_pct < MIN_SECTOR_INDEX_PCT:
                skip("sector_below_threshold")
                continue

        exch, token = exch_tok
        quote = quotes.get(str(token))
        momentum = 0.0
        volume = 0
        if quote is not None:
            open_px = _quote_float(quote, "open")
            prev_close = _quote_float(quote, "close")
            ltp = _quote_float(quote, "ltp")
            volume = int(_quote_float(quote, "tradeVolume", "totalTradedVolume", "volume") or 0)
            if open_px and prev_close and prev_close > 0:
                gap_pct = _compute_pct_change(prev_close, open_px)
                if abs(gap_pct) > MAX_GAP_PCT:
                    skip("gap_exceeds_max")
                    continue
            if ltp and open_px and open_px > 0:
                momentum = _compute_pct_change(open_px, ltp)
            if volume <= 0:
                skip("no_trade_volume")
                continue

        ranked.append(
            {
                "symbol": symbol,
                "sector": sector,
                "exchange": exch,
                "token": token,
                "quote": quote,
                "is_momentum": is_momentum,
                "score": (
                    1 if _normalise_symbol(symbol) in priority else 0,
                    1 if is_momentum else 0,
                    round(sector_pct, 4),
                    round(momentum, 4),
                    volume,
                ),
            }
        )

    ranked.sort(key=lambda item: item["score"], reverse=True)
    return ranked[: max(1, max_candidates)], skips


def fetch_broker_snapshot(smart_api: Any, logger: logging.Logger) -> Dict[str, Any]:
    """Fetch current holdings, broker positions, and available cash from Angel One."""
    snapshot: Dict[str, Any] = {
        "fetched_at": datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S"),
        "connected": smart_api is not None,
        "holdings": [],
        "holdings_summary": {},
        "positions": [],
        "funds": {},
        "error": None,
    }
    if smart_api is None:
        # Add fallback data for paper trading mode
        snapshot["error"] = "Paper trading mode - no broker connection"
        snapshot["funds"] = {
            "availablecash": DAILY_BUDGET_INR,
            "availablelimitmargin": DAILY_BUDGET_INR * LEVERAGE,
            "net": DAILY_BUDGET_INR,
        }
        return snapshot

    errors: List[str] = []

    # 1. Holdings
    try:
        raw_h = smart_api.allholding()
        if isinstance(raw_h, dict) and raw_h.get("status"):
            data_h = raw_h.get("data") or {}
            holdings_list = data_h.get("holdings") or []
            snapshot["holdings"] = [
                {
                    "symbol": h.get("tradingsymbol"),
                    "exchange": h.get("exchange"),
                    "quantity": h.get("quantity"),
                    "avg_price": h.get("averageprice"),
                    "ltp": h.get("ltp"),
                    "pnl": h.get("profitandloss"),
                    "pnl_pct": h.get("pnlpercentage"),
                    "product": h.get("product"),
                }
                for h in holdings_list
            ]
            totals = data_h.get("totalholding") or {}
            snapshot["holdings_summary"] = {
                "total_value": totals.get("totalholdingvalue"),
                "invested_value": totals.get("totalinvvalue"),
                "total_pnl": totals.get("totalprofitandloss"),
                "total_pnl_pct": totals.get("totalpnlpercentage"),
            }
    except Exception as exc:
        errors.append(f"holdings: {exc}")

    # 2. Intraday / Delivery Positions
    try:
        raw_p = smart_api.position()
        if isinstance(raw_p, dict) and raw_p.get("status"):
            pos_list = raw_p.get("data") or []
            snapshot["positions"] = [
                {
                    "symbol": p.get("tradingsymbol"),
                    "token": p.get("symboltoken"),
                    "exchange": p.get("exchange"),
                    "product": p.get("producttype"),
                    "netqty": p.get("netqty"),
                    "buyavg": p.get("buyavgprice"),
                    "sellavg": p.get("sellavgprice"),
                    "ltp": p.get("ltp"),
                    "pnl": p.get("pnl"),
                    "unrealised": p.get("unrealised"),
                    "realised": p.get("realised"),
                }
                for p in pos_list
            ]
    except Exception as exc:
        errors.append(f"positions: {exc}")

    # 3. Available Funds
    try:
        raw_rms = smart_api.rmsLimit()
        if isinstance(raw_rms, dict) and raw_rms.get("status") and isinstance(raw_rms.get("data"), dict):
            d = raw_rms["data"]
            # Angel sometimes uses different key casing/variants across SDK versions.
            snapshot["funds"] = {
                "availablecash": d.get("availablecash") if d.get("availablecash") not in (None, "") else d.get("availableCash"),
                "availablelimitmargin": d.get("availablelimitmargin") if d.get("availablelimitmargin") not in (None, "") else d.get("availableintradaypayin"),
                "net": d.get("net"),
                "utiliseddebits": d.get("utiliseddebits") if d.get("utiliseddebits") not in (None, "") else d.get("utiliseddebits"),
                "m2munrealized": d.get("m2munrealized"),
                "m2mrealized": d.get("m2mrealized"),
            }
            logger.info(f"Broker funds fetched: availablecash={snapshot['funds'].get('availablecash')} net={snapshot['funds'].get('net')}")
        else:
            errors.append(f"funds: {raw_rms}")
            logger.warning(f"Broker funds fetch unexpected response: {raw_rms}")
    except Exception as exc:
        errors.append(f"funds: {exc}")
        logger.warning(f"Broker funds fetch failed: {exc}")

    if errors:
        snapshot["error"] = "; ".join(errors)
        logger.debug(f"Broker snapshot partial errors: {snapshot['error']}")
    return snapshot


class LLMGatekeeper:
    """Batched, quota-protected optional LLM reviewer with 429 cooldown."""

    def __init__(
        self,
        max_calls_per_day: int = MAX_LLM_CALLS_PER_DAY,
        min_interval_sec: float = MIN_LLM_INTERVAL_SEC,
        cooldown_sec: float = LLM_COOLDOWN_SEC,
    ) -> None:
        self.max_calls_per_day = max_calls_per_day
        self.min_interval_sec = min_interval_sec
        self.cooldown_sec = cooldown_sec
        self.date_str = datetime.now(IST).strftime("%Y-%m-%d")
        self.calls_today = 0
        self._last_call_ts = 0.0
        self._cooldown_until = 0.0

    def reset_if_new_day(self) -> None:
        today = datetime.now(IST).strftime("%Y-%m-%d")
        if today != self.date_str:
            self.date_str = today
            self.calls_today = 0
            self._cooldown_until = 0.0

    def cooldown_remaining_sec(self) -> int:
        return max(0, int(self._cooldown_until - time.monotonic()))

    @staticmethod
    def _compact_journal(recent_journal: List[Dict[str, Any]]) -> Dict[str, Any]:
        tail = recent_journal[-5:]
        wins = sum(1 for t in recent_journal if float(t.get("net_pnl", 0.0)) > 0)
        losses = sum(1 for t in recent_journal if float(t.get("net_pnl", 0.0)) < 0)
        return {
            "recent_wins": wins,
            "recent_losses": losses,
            "last_5": [
                {
                    "sym": t.get("symbol"),
                    "net": t.get("net_pnl"),
                    "reason": t.get("exit_reason"),
                }
                for t in tail
            ],
        }

    def review_batch(
        self,
        candidates: List[Dict[str, Any]],
        recent_journal: List[Dict[str, Any]],
        logger: logging.Logger,
    ) -> Tuple[Optional[str], str]:
        """Select at most 1 symbol from top candidates in a single LLM request."""
        self.reset_if_new_day()
        if not candidates:
            return None, "no_candidates"
        if not _env_bool("LLM_ENABLED", False):
            return candidates[0]["symbol"], "llm_disabled"

        gemini_key = os.getenv("GEMINI_API_KEY", "").strip()
        openai_key = os.getenv("OPENAI_API_KEY", "").strip()
        if not gemini_key and not openai_key:
            return candidates[0]["symbol"], "llm_no_api_key"

        if self.calls_today >= self.max_calls_per_day:
            return candidates[0]["symbol"], "llm_daily_cap_fallback"
        if time.monotonic() < self._cooldown_until:
            return candidates[0]["symbol"], "llm_cooldown_fallback"
        if (time.monotonic() - self._last_call_ts) < self.min_interval_sec:
            return candidates[0]["symbol"], "llm_interval_fallback"

        compact_cands = [
            {
                "symbol": c["symbol"],
                "sector": c["sector"],
                "sector_pct": c["sector_pct"],
                "gap_pct": c["gap_pct"],
                "wick": c["top_wick_ratio"],
                "entry": c["entry_price"],
                "target": c["target_price"],
                "sl": c["stop_loss"],
                "qty": c["qty"],
            }
            for c in candidates[:3]
        ]
        prompt = (
            "You are an intraday NSE equity risk reviewer. Pick at most ONE best long MIS setup "
            "from the candidates, or none if risky. Respond ONLY in strict JSON: "
            "{\"symbol\": \"SYMBOL_OR_NONE\", \"reason\": \"short reason\"}.\n"
            f"Candidates: {json.dumps(compact_cands)}\n"
            f"Journal: {json.dumps(self._compact_journal(recent_journal))}"
        )

        self._last_call_ts = time.monotonic()
        self.calls_today += 1
        try:
            if gemini_key:
                model = os.getenv("GEMINI_MODEL", "gemini-2.5-flash").strip()
                url = (
                    f"https://generativelanguage.googleapis.com/v1beta/models/"
                    f"{model}:generateContent?key={gemini_key}"
                )
                body = {
                    "contents": [{"parts": [{"text": prompt}]}],
                    "generationConfig": {"responseMimeType": "application/json", "temperature": 0.1},
                }
                req = urllib.request.Request(
                    url,
                    data=json.dumps(body).encode("utf-8"),
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with urllib.request.urlopen(req, timeout=12) as resp:
                    raw = json.loads(resp.read().decode("utf-8"))
                text = raw["candidates"][0]["content"]["parts"][0]["text"]
            else:
                model = os.getenv("OPENAI_MODEL", "gpt-4o-mini").strip()
                url = "https://api.openai.com/v1/chat/completions"
                body = {
                    "model": model,
                    "temperature": 0.1,
                    "response_format": {"type": "json_object"},
                    "messages": [{"role": "user", "content": prompt}],
                }
                req = urllib.request.Request(
                    url,
                    data=json.dumps(body).encode("utf-8"),
                    headers={
                        "Content-Type": "application/json",
                        "Authorization": f"Bearer {openai_key}",
                    },
                    method="POST",
                )
                with urllib.request.urlopen(req, timeout=12) as resp:
                    raw = json.loads(resp.read().decode("utf-8"))
                text = raw["choices"][0]["message"]["content"]

            parsed = json.loads(text)
            chosen = str(parsed.get("symbol") or "NONE").strip()
            reason = str(parsed.get("reason") or "llm")
            valid_syms = {c["symbol"] for c in compact_cands}
            if chosen in valid_syms:
                return chosen, reason
            return None, f"llm_skip:{reason}"

        except urllib.error.HTTPError as exc:
            if exc.code in (429, 503):
                self._cooldown_until = time.monotonic() + self.cooldown_sec
                logger.warning(
                    f"LLM HTTP {exc.code} rate limit; entering {self.cooldown_sec:.0f}s cooldown"
                )
                return candidates[0]["symbol"], f"llm_http_{exc.code}_fallback"
            logger.warning(f"LLM HTTP {exc.code} error; fallback to rule order")
            return candidates[0]["symbol"], f"llm_http_{exc.code}_fallback"
        except Exception as exc:
            logger.warning(f"LLM gatekeeper fallback ({exc})")
            return candidates[0]["symbol"], "llm_error_fallback"


def _place_mis_order(
    smart_api: Any,
    exchange: str,
    symbol: str,
    token: str,
    side: str,
    qty: int,
    logger: logging.Logger,
) -> Tuple[bool, str]:
    """Place a live INTRADAY MARKET order via Angel One SmartApi."""
    orderparams = {
        "variety": "NORMAL",
        "tradingsymbol": get_order_symbol(symbol),
        "symboltoken": token,
        "transactiontype": side,
        "exchange": exchange,
        "ordertype": "MARKET",
        "producttype": "INTRADAY",
        "duration": "DAY",
        "price": "0",
        "quantity": str(qty),
    }
    try:
        resp = smart_api.placeOrder(orderparams)
        if isinstance(resp, str) and resp.strip():
            return True, resp.strip()
        if isinstance(resp, dict) and resp.get("status"):
            oid = str((resp.get("data") or {}).get("orderid") or "LIVE-OK")
            return True, oid
        logger.error(f"placeOrder failed for {side} {symbol}: {resp}")
        return False, str(resp)
    except Exception as exc:
        logger.error(f"placeOrder exception for {side} {symbol}: {exc}")
        return False, str(exc)


def _compute_pct_change(base: float, current: float) -> float:
    if base <= 0:
        return 0.0
    return ((current - base) / base) * 100.0


def filter_regular_session_candles(candles: List[Any]) -> List[Any]:
    """Drop any pre-open candles before 09:15 IST to avoid opening auction distortions."""
    out: List[Any] = []
    for bar in candles:
        try:
            dt = _parse_candle_dt(bar[0])
            if dt.time() >= PEAK_MORNING_START:
                out.append(bar)
        except Exception:
            out.append(bar)
    return out


def compute_rsi(closes: List[float], period: int = 14) -> Optional[float]:
    """Compute Wilder RSI on closes; adapts period early in session if >= 7 closes exist."""
    if len(closes) < 7:
        return None
    eff_period = min(period, len(closes) - 1)
    gains: List[float] = []
    losses: List[float] = []
    for i in range(1, len(closes)):
        diff = closes[i] - closes[i - 1]
        gains.append(max(diff, 0.0))
        losses.append(max(-diff, 0.0))

    avg_gain = sum(gains[:eff_period]) / eff_period
    avg_loss = sum(losses[:eff_period]) / eff_period
    for i in range(eff_period, len(gains)):
        avg_gain = ((avg_gain * (eff_period - 1)) + gains[i]) / eff_period
        avg_loss = ((avg_loss * (eff_period - 1)) + losses[i]) / eff_period

    if avg_loss == 0:
        return 100.0 if avg_gain > 0 else 50.0
    rs = avg_gain / avg_loss
    return round(100.0 - (100.0 / (1.0 + rs)), 2)


def compute_atr(candles: List[Any], period: int = 14) -> Optional[float]:
    """Average True Range over the last ``period`` bars (Wilder-style mean).

    ``candles`` are OHLCV sequences like ``[ts, open, high, low, close, vol]``.
    Returns ``None`` until at least 2 bars are available so callers can fall
    back to a percentage stop early in the session.
    """
    if not candles or len(candles) < 2:
        return None
    bars = list(candles)[-(period + 1):]
    true_ranges: List[float] = []
    prev_close: Optional[float] = None
    for bar in bars:
        try:
            high = float(bar[2])
            low = float(bar[3])
        except (TypeError, ValueError, IndexError):
            continue
        if prev_close is None:
            true_ranges.append(high - low)
        else:
            true_ranges.append(
                max(high - low, abs(high - prev_close), abs(low - prev_close))
            )
        prev_close = float(bar[4])
    if not true_ranges:
        return None
    return round(sum(true_ranges) / len(true_ranges), 4)


def compute_supertrend(candles: List[Any], period: int = 10, multiplier: float = 3.0) -> Optional[Dict[str, Any]]:
    """Compute Supertrend on OHLC candles. Returns latest direction/value."""
    if not candles or len(candles) < max(2, period + 1):
        return None
    highs = [float(b[2]) for b in candles]
    lows = [float(b[3]) for b in candles]
    closes = [float(b[4]) for b in candles]
    trs: List[float] = []
    for i in range(len(candles)):
        hl = highs[i] - lows[i]
        if i == 0:
            trs.append(hl)
        else:
            trs.append(max(hl, abs(highs[i] - closes[i - 1]), abs(lows[i] - closes[i - 1])))
    # Wilder ATR
    atrs: List[Optional[float]] = [None] * len(candles)
    if len(trs) < period:
        return None
    atr = sum(trs[:period]) / period
    atrs[period - 1] = atr
    for i in range(period, len(trs)):
        atr = ((atr * (period - 1)) + trs[i]) / period
        atrs[i] = atr

    final_upper: List[Optional[float]] = [None] * len(candles)
    final_lower: List[Optional[float]] = [None] * len(candles)
    direction: List[Optional[int]] = [None] * len(candles)  # 1=BUY, -1=SELL

    for i in range(len(candles)):
        a = atrs[i]
        if a is None:
            continue
        hl2 = (highs[i] + lows[i]) / 2.0
        basic_upper = hl2 + multiplier * a
        basic_lower = hl2 - multiplier * a

        if i == 0 or final_upper[i - 1] is None:
            fu = basic_upper
            fl = basic_lower
        else:
            prev_fu = float(final_upper[i - 1])
            prev_fl = float(final_lower[i - 1])
            fu = basic_upper if (basic_upper < prev_fu or closes[i - 1] > prev_fu) else prev_fu
            fl = basic_lower if (basic_lower > prev_fl or closes[i - 1] < prev_fl) else prev_fl

        if i == 0 or direction[i - 1] is None:
            d = 1 if closes[i] >= fu else -1
        else:
            prev_d = int(direction[i - 1])
            prev_fu = float(final_upper[i - 1])
            prev_fl = float(final_lower[i - 1])
            if prev_d == 1:
                d = -1 if closes[i] < fl else 1
            else:
                d = 1 if closes[i] > fu else -1

        final_upper[i] = fu
        final_lower[i] = fl
        direction[i] = d

    # latest valid
    idx = len(candles) - 1
    while idx >= 0 and direction[idx] is None:
        idx -= 1
    if idx < 0:
        return None
    d = int(direction[idx])
    val = float(final_lower[idx]) if d == 1 else float(final_upper[idx])
    return {"direction": d, "value": round(val, 4), "atr": atrs[idx]}


def compute_parabolic_sar(
    candles: List[Any],
    af_start: float = 0.02,
    af_step: float = 0.02,
    af_max: float = 0.2,
) -> Optional[Dict[str, Any]]:
    """Compute Parabolic SAR. Returns latest direction/value."""
    if not candles or len(candles) < 2:
        return None
    highs = [float(b[2]) for b in candles]
    lows = [float(b[3]) for b in candles]
    closes = [float(b[4]) for b in candles]

    bull = closes[1] >= closes[0]
    ep = highs[0] if bull else lows[0]
    sar = lows[0] if bull else highs[0]
    af = af_start
    out_dir = 1 if bull else -1
    out_sar = sar

    for i in range(1, len(candles)):
        prev_sar = sar
        sar = prev_sar + af * (ep - prev_sar)
        if bull:
            sar = min(sar, lows[i - 1], lows[i - 2] if i >= 2 else lows[i - 1])
            if lows[i] < sar:
                bull = False
                sar = ep
                ep = lows[i]
                af = af_start
            else:
                if highs[i] > ep:
                    ep = highs[i]
                    af = min(af_max, af + af_step)
        else:
            sar = max(sar, highs[i - 1], highs[i - 2] if i >= 2 else highs[i - 1])
            if highs[i] > sar:
                bull = True
                sar = ep
                ep = highs[i]
                af = af_start
            else:
                if lows[i] < ep:
                    ep = lows[i]
                    af = min(af_max, af + af_step)
        out_dir = 1 if bull else -1
        out_sar = sar

    return {"direction": out_dir, "value": round(float(out_sar), 4), "af": round(af, 4)}


def _compute_ema_series(values: List[float], period: int) -> List[float]:
    """Exponential moving average seeded with the first value.

    Seeding with the first close lets the MACD filter operate from the opening
    session instead of waiting for a full slow-period warm-up.
    """
    if not values or period <= 0:
        return []
    alpha = 2.0 / (float(period) + 1.0)
    ema = float(values[0])
    out: List[float] = [ema]
    for value in values[1:]:
        ema = (alpha * float(value)) + ((1.0 - alpha) * ema)
        out.append(ema)
    return out


def compute_macd(
    closes: List[float],
    fast_period: int = MACD_FAST_PERIOD,
    slow_period: int = MACD_SLOW_PERIOD,
    signal_period: int = MACD_SIGNAL_PERIOD,
) -> Optional[Dict[str, float]]:
    """Compute MACD line, signal line, and histogram on completed closes."""
    if len(closes) < max(3, MACD_MIN_CLOSES):
        return None

    fast = max(1, int(fast_period))
    slow = max(fast + 1, int(slow_period))
    signal = max(1, int(signal_period))

    fast_ema = _compute_ema_series(closes, fast)
    slow_ema = _compute_ema_series(closes, slow)
    macd_series = [f - s for f, s in zip(fast_ema, slow_ema)]
    signal_series = _compute_ema_series(macd_series, signal)
    histogram_series = [m - s for m, s in zip(macd_series, signal_series)]
    if len(histogram_series) < 2:
        return None

    return {
        "macd": round(macd_series[-1], 4),
        "signal": round(signal_series[-1], 4),
        "histogram": round(histogram_series[-1], 4),
        "prev_histogram": round(histogram_series[-2], 4),
        "prev_macd": round(macd_series[-2], 4),
    }


def compute_vwap(candles: List[Any]) -> Optional[float]:
    """Compute intraday cumulative VWAP from regular-session OHLCV candles."""
    pv_sum = 0.0
    vol_sum = 0.0
    for bar in candles:
        h, l, c, v = float(bar[2]), float(bar[3]), float(bar[4]), float(bar[5])
        if v <= 0:
            continue
        typical = (h + l + c) / 3.0
        pv_sum += typical * v
        vol_sum += v
    if vol_sum <= 0:
        return None
    return round(pv_sum / vol_sum, 2)



def get_opening_range(reg_candles: List[Any]) -> Optional[Dict[str, float]]:
    """Return ORH/ORL from 09:15,09:20,09:25,09:30 5-minute bars."""
    bars = []
    for b in reg_candles:
        try:
            ts = _parse_candle_dt(b[0])
        except Exception:
            continue
        t = ts.time()
        if ORB_WINDOW_START <= t < ORB_WINDOW_END:
            bars.append(b)
    if len(bars) < 4:
        return None
    bars = sorted(bars, key=lambda x: _parse_candle_dt(x[0]))[:4]
    orh = max(float(b[2]) for b in bars)
    orl = min(float(b[3]) for b in bars)
    return {"orh": round(orh, 2), "orl": round(orl, 2), "bars": len(bars)}


def orb_daily_realized_loss(state: "DailyTradeState") -> float:
    with state.lock:
        closed = state.data.get("closed_trades", [])
        return round(sum(min(0.0, float(t.get("net_pnl", 0.0))) for t in closed), 2)


def orb_entries_allowed(state: "DailyTradeState", symbol: str) -> Tuple[bool, str]:
    if not ORB_STRATEGY:
        return True, "ok"
    with state.lock:
        open_map = state.data.get("open_positions", {})
        closed = state.data.get("closed_trades", [])
        if len(open_map) >= ORB_MAX_CONCURRENT:
            return False, "max_concurrent_reached"
        total = len(closed) + len(open_map)
        if ORB_MAX_TRADES_PER_DAY > 0 and total >= ORB_MAX_TRADES_PER_DAY:
            return False, "max_daily_trades_reached"
        sym_entries = sum(1 for t in closed if t.get("symbol") == symbol) + (1 if symbol in open_map else 0)
        if ORB_MAX_ENTRIES_PER_SYMBOL_PER_DAY > 0 and sym_entries >= ORB_MAX_ENTRIES_PER_SYMBOL_PER_DAY:
            return False, "max_symbol_entries_day"
        realized_loss = sum(min(0.0, float(t.get("net_pnl", 0.0))) for t in closed)
        if ORB_DAILY_LOSS_CAP_INR > 0 and realized_loss <= -abs(ORB_DAILY_LOSS_CAP_INR):
            return False, "daily_loss_cap_reached"
    return True, "ok"

def _macd_entry_signal(
    macd_line: float,
    macd_signal: float,
    macd_hist: float,
    prev_hist: float,
    prev_macd: float,
    entry_price: float,
) -> Tuple[bool, str]:
    """Return (allowed, state) for the MACD entry rule.

    Allowed when MACD is already bullish (line above signal) or when it is
    slightly below the signal line but rising and closing the gap, i.e. it is
    approaching a bullish crossover. State is "bullish", "about_to_cross" or
    "reject".
    """
    macd_bullish = macd_line > macd_signal
    if macd_bullish:
        return True, "bullish"

    cross_tolerance = max(entry_price * (MACD_CROSS_TOLERANCE_PCT / 100.0), 0.01)
    # hist == macd - signal, so a rising histogram below zero means the gap to
    # the signal line is closing (approaching a bullish crossover).
    gap = macd_hist
    gap_closing = abs(gap) < abs(prev_hist)
    macd_rising = macd_line > prev_macd
    histogram_rising = gap > prev_hist
    near_cross = abs(gap) <= cross_tolerance
    closing_into_cross = near_cross or (
        gap_closing and abs(gap) <= cross_tolerance * 2.0
    )
    about_to_cross = macd_rising and histogram_rising and closing_into_cross
    return (True, "about_to_cross") if about_to_cross else (False, "reject")


def _improved_consecutive_losses(closed: List[Dict[str, Any]]) -> int:
    """Count the current run of losing trades at the end of the day."""
    streak = 0
    for trade in reversed(closed):
        net = float(trade.get("net_pnl", 0.0))
        if net < 0:
            streak += 1
        elif net > 0:
            break
    return streak


def score_signal_components(
    *,
    rsi: Optional[float],
    macd_line: float,
    macd_signal: float,
    macd_hist: float,
    prev_hist: float,
    macd_state: str,
    vwap_ext_pct: float,
    price_above_vwap: bool,
    vol_ratio: float,
    breakout_pct: float,
    sector_pct: float,
    nifty_pct: Optional[float],
) -> Dict[str, Any]:
    """Return a 0-100 confidence score with component breakdown.

    Weights are configurable via env vars. This is a decision aid only; it does
    not replace hard risk gates. Scores are capped to [0, weight].
    """
    breakdown: Dict[str, float] = {}

    # RSI (15): best around 55-65; penalize overbought/choppy.
    rsi_score = 0.0
    if rsi is not None:
        if 55 <= rsi <= 65:
            rsi_score = CONFIDENCE_W_RSI
        elif 50 <= rsi < 55 or 65 < rsi <= 70:
            rsi_score = CONFIDENCE_W_RSI * 0.7
        elif 45 <= rsi < 50 or 70 < rsi <= 75:
            rsi_score = CONFIDENCE_W_RSI * 0.35
        else:
            rsi_score = 0.0
    breakdown["rsi"] = round(rsi_score, 2)

    # MACD (20): bullish crossover/hist strength.
    macd_score = 0.0
    if macd_state == "bullish":
        macd_score += CONFIDENCE_W_MACD * 0.6
        if macd_hist > prev_hist:
            macd_score += CONFIDENCE_W_MACD * 0.25
        if macd_line >= 0:
            macd_score += CONFIDENCE_W_MACD * 0.15
    elif macd_state == "about_to_cross":
        macd_score += CONFIDENCE_W_MACD * 0.45
        if macd_hist > prev_hist:
            macd_score += CONFIDENCE_W_MACD * 0.25
    breakdown["macd"] = round(min(CONFIDENCE_W_MACD, macd_score), 2)

    # VWAP (15): above VWAP is required; closer is better than overextended.
    vwap_score = 0.0
    if price_above_vwap:
        if 0.0 <= vwap_ext_pct <= 0.8:
            vwap_score = CONFIDENCE_W_VWAP
        elif 0.8 < vwap_ext_pct <= 1.5:
            vwap_score = CONFIDENCE_W_VWAP * 0.7
        elif 1.5 < vwap_ext_pct <= 2.0:
            vwap_score = CONFIDENCE_W_VWAP * 0.35
    breakdown["vwap"] = round(vwap_score, 2)

    # Volume (15): relative participation.
    if vol_ratio >= 2.0:
        vol_score = CONFIDENCE_W_VOLUME
    elif vol_ratio >= 1.5:
        vol_score = CONFIDENCE_W_VOLUME * 0.8
    elif vol_ratio >= 1.2:
        vol_score = CONFIDENCE_W_VOLUME * 0.55
    elif vol_ratio >= 1.0:
        vol_score = CONFIDENCE_W_VOLUME * 0.25
    else:
        vol_score = 0.0
    breakdown["volume"] = round(vol_score, 2)

    # Breakout (20): meaningful move above prior high, but not absurd.
    if breakout_pct >= 0.8:
        brk_score = CONFIDENCE_W_BREAKOUT
    elif breakout_pct >= 0.5:
        brk_score = CONFIDENCE_W_BREAKOUT * 0.8
    elif breakout_pct >= 0.3:
        brk_score = CONFIDENCE_W_BREAKOUT * 0.6
    elif breakout_pct >= 0.15:
        brk_score = CONFIDENCE_W_BREAKOUT * 0.35
    else:
        brk_score = 0.0
    breakdown["breakout"] = round(brk_score, 2)

    # Sector/mkt momentum (15).
    sec_score = 0.0
    if sector_pct >= 1.0:
        sec_score += CONFIDENCE_W_SECTOR * 0.7
    elif sector_pct >= 0.3:
        sec_score += CONFIDENCE_W_SECTOR * 0.55
    elif sector_pct >= 0.0:
        sec_score += CONFIDENCE_W_SECTOR * 0.35
    elif sector_pct >= -0.3:
        sec_score += CONFIDENCE_W_SECTOR * 0.15
    if nifty_pct is not None:
        if nifty_pct >= 0.3:
            sec_score += CONFIDENCE_W_SECTOR * 0.3
        elif nifty_pct >= 0.0:
            sec_score += CONFIDENCE_W_SECTOR * 0.2
        elif nifty_pct >= -0.25:
            sec_score += CONFIDENCE_W_SECTOR * 0.1
    breakdown["sector"] = round(min(CONFIDENCE_W_SECTOR, sec_score), 2)

    total = round(sum(breakdown.values()), 2)
    if total >= 85:
        label = "HIGH"
    elif total >= 75:
        label = "ENTRY"
    elif total >= 60:
        label = "WATCH"
    else:
        label = "REJECT"
    return {"score": total, "label": label, "breakdown": breakdown}


def _improved_entries_allowed(state: DailyTradeState) -> Tuple[bool, str]:
    """Capital-preservation gate for the improved profile.

    Blocks new entries after the daily loss cap, three consecutive losses, the
    daily trade limit, or when the concurrent-position limit is reached.
    """
    if not IMPROVED_STRATEGY:
        return True, "ok"
    stats = state.summary_stats()
    if (
        IMPROVED_MAX_TRADES_PER_DAY > 0
        and int(stats["total_trades"]) >= IMPROVED_MAX_TRADES_PER_DAY
    ):
        return False, "improved_max_trades_day"
    if IMPROVED_MAX_CONCURRENT > 0 and int(stats["open_count"]) >= IMPROVED_MAX_CONCURRENT:
        return False, "improved_max_concurrent"
    if IMPROVED_MAX_DAILY_LOSS_INR > 0 and float(stats["net_pnl"]) <= -abs(
        IMPROVED_MAX_DAILY_LOSS_INR
    ):
        return False, "improved_daily_loss_cap"
    if _improved_consecutive_losses(
        state.closed_trades_snapshot()
    ) >= IMPROVED_MAX_CONSECUTIVE_LOSSES:
        return False, "improved_consecutive_losses"
    return True, "ok"


def _symbol_entries_today(state: DailyTradeState, symbol: str) -> int:
    with state.lock:
        closed = state.data.get("closed_trades", [])
        opens = state.data.get("open_positions", {})
    n = sum(1 for t in closed if t.get("symbol") == symbol)
    if symbol in opens:
        n += 1
    return n


def _max_entries_for_symbol() -> int:
    return (
        IMPROVED_MAX_ENTRIES_PER_SYMBOL_PER_DAY
        if IMPROVED_STRATEGY
        else MAX_ENTRIES_PER_SYMBOL_PER_DAY
    )


def _improved_stop_target(
    entry_price: float,
    atr: Optional[float],
    signal_low: float,
) -> Tuple[float, float, float]:
    """Return (stop_loss, target_price, risk_per_share) for the improved profile.

    The stop is ATR-based (clamped to a sane percentage band) and the target is
    either a multiple of that risk or an ATR multiple, per IMPROVED_TARGET_MODE.
    """
    if IMPROVED_USE_ATR_STOP and atr and atr > 0:
        risk = atr * IMPROVED_ATR_STOP_MULT
    else:
        risk = entry_price * STOP_LOSS_MIN_PCT
    # Keep the stop outside normal noise but never absurdly wide.
    risk = max(risk, entry_price * IMPROVED_MIN_STOP_PCT)
    risk = min(risk, entry_price * IMPROVED_MAX_STOP_PCT)
    if signal_low > 0:
        # Never place the stop above the signal candle's low by more than the
        # clamp allows; this keeps the stop below the setup's invalidation.
        risk = min(risk, max(entry_price - signal_low, entry_price * IMPROVED_MIN_STOP_PCT))

    if IMPROVED_TARGET_MODE == "ATR" and atr and atr > 0:
        target_move = atr * IMPROVED_ATR_TARGET_MULT
    else:
        target_move = risk * IMPROVED_TARGET_R
    target_move = max(target_move, entry_price * 0.0005, 0.01)

    stop_loss = round(entry_price - risk, 2)
    target_price = round(entry_price + target_move, 2)
    return stop_loss, target_price, round(risk, 4)


def _improved_order_qty(
    entry_price: float,
    stop_loss: float,
    committed_margin: float,
) -> Tuple[int, float, float]:
    """Size an improved-profile trade from stop distance and deployed capital.

    Quantity is capped by the per-trade rupee risk and by the 50% capital
    deployment limit (converted to notional via LEVERAGE).
    """
    risk_per_share = entry_price - stop_loss
    if entry_price <= 0 or risk_per_share <= 0 or IMPROVED_RISK_PER_TRADE_INR <= 0:
        return 0, 0.0, 0.0
    qty_by_risk = int(IMPROVED_RISK_PER_TRADE_INR // risk_per_share)

    deploy_capital = DAILY_BUDGET_INR * IMPROVED_DEPLOY_CAPITAL_PCT
    remaining_margin = max(0.0, deploy_capital - committed_margin)
    notional_cap = remaining_margin * max(LEVERAGE, 1.0)
    qty_by_capital = int(notional_cap // entry_price)

    qty = min(qty_by_risk, qty_by_capital)
    if qty < MIN_AFFORDABLE_SHARES:
        return 0, round(remaining_margin, 2), 0.0
    return qty, round(remaining_margin, 2), round(qty * entry_price, 2)


def _improved_momentum_fade(
    candles: List[Any],
    pos: Dict[str, Any],
    cur_price: float,
) -> Optional[str]:
    """Return an exit reason when a profitable trade loses momentum.

    Also exits when the entry is invalidated (price loses VWAP while underwater).
    ``candles`` must only contain bars completed up to (and including) the
    current bar so this cannot look into the future.
    """
    if not IMPROVED_STRATEGY or not candles:
        return None
    entry = float(pos.get("entry_price") or 0.0)
    initial_sl = float(pos.get("initial_stop_loss") or pos.get("stop_loss") or 0.0)
    if entry <= 0 or initial_sl <= 0:
        return None
    risk = entry - initial_sl
    if risk <= 0:
        return None
    profit = cur_price - entry

    vwap = compute_vwap(candles)
    if (
        profit <= -0.5 * risk
        and vwap is not None
        and cur_price < vwap * (1.0 - 0.0015)
    ):
        return "ENTRY_INVALID_VWAP"

    if profit < IMPROVED_MOMENTUM_MIN_PROFIT_R * risk:
        return None

    closes = [float(b[4]) for b in candles]
    macd = compute_macd(closes)
    if macd is not None:
        hist = float(macd["histogram"])
        prev_hist = float(macd["prev_histogram"])
        if hist < 0 and hist < prev_hist:
            return "MOMENTUM_FADE"
    rsi = compute_rsi(closes, period=14)
    if rsi is not None and rsi < 45.0:
        return "MOMENTUM_FADE"
    return None


def _improved_trailing_stop(
    pos: Dict[str, Any],
    observed_high: float,
) -> Optional[float]:
    """Ratchet the stop up once a trade is in profit (breakeven + ATR trail)."""
    if not IMPROVED_STRATEGY or observed_high <= 0:
        return None
    entry = float(pos.get("entry_price") or 0.0)
    initial_sl = float(pos.get("initial_stop_loss") or pos.get("stop_loss") or 0.0)
    current_sl = float(pos.get("stop_loss") or 0.0)
    if entry <= 0 or initial_sl <= 0:
        return None
    risk = entry - initial_sl
    if risk <= 0:
        return None

    new_stop = current_sl
    # Move to breakeven after a modest favourable move.
    if observed_high >= entry + IMPROVED_BREAKEVEN_AFTER_R * risk:
        new_stop = max(new_stop, entry)
    # ATR trail once the trade has earned the trail trigger.
    atr = float(pos.get("metrics", {}).get("atr") or 0.0)
    if atr > 0 and observed_high >= entry + IMPROVED_TRAIL_AFTER_R * risk:
        trailed = observed_high - IMPROVED_TRAIL_ATR_MULT * atr
        new_stop = max(new_stop, max(trailed, entry))

    if new_stop <= current_sl:
        return None
    return round(new_stop, 2)


def evaluate_candle_bars(
    symbol: str,
    sector: str,
    exch: str,
    token: str,
    sector_pct: float,
    candle_interval: str,
    intraday_candles: List[Any],
    prev_close: Optional[float],
    entry_price: float,
    smart_api: Any,
    state: DailyTradeState,
    logger: logging.Logger,
    dry_run: bool,
    ignore_sector_filter: bool = False,
    nifty_pct: Optional[float] = None,
    slippage_pct: float = 0.0,
) -> Tuple[Optional[Dict[str, Any]], str]:
    """Shared strategy evaluator: regular session only, price+VWAP+volume+RSI+MACD filters."""
    # --- ORB strategy (user-specified) ---
    if ORB_STRATEGY:
        reg_candles = filter_regular_session_candles(intraday_candles)
        if len(reg_candles) < 5:
            return None, "stock_candles_unavailable"
        signal_bar = reg_candles[-2]
        try:
            signal_dt = _parse_candle_dt(signal_bar[0])
            sig_time = signal_dt.time()
        except Exception:
            return None, "bad_signal_time"
        if sig_time < ORB_EVAL_START:
            return None, "orb_before_window"
        # Opening range from 09:15-09:35 (4 bars)
        orng = get_opening_range(reg_candles[:-1])  # exclude current incomplete bar context; uses completed bars incl signal
        if orng is None:
            orng = get_opening_range(reg_candles)
        if orng is None:
            return None, "orb_range_unavailable"
        orh = float(orng["orh"])
        orl = float(orng["orl"])
        if orh <= orl or orl <= 0:
            return None, "orb_invalid_range"

        _, s_open, s_high, s_low, s_close, s_vol = signal_bar
        s_open, s_high, s_low, s_close = float(s_open), float(s_high), float(s_low), float(s_close)
        # Trigger when price touches/crosses above ORH (high > ORH), not only on close above ORH.
        if s_high <= orh:
            return None, "orb_not_above_orh"
        # Reject late/chase "breakouts": the signal bar must contain the cross,
        # i.e. it opened at/below ORH and traded through it.
        if ORB_REQUIRE_FRESH_CROSS and not orb_signal_crosses_range(signal_bar, orh):
            logger.info(
                f"Entry rejected {symbol}: orb_no_fresh_cross "
                f"(ORH={orh:.2f} bar open={s_open:.2f} low={s_low:.2f} high={s_high:.2f})"
            )
            return None, "orb_no_fresh_cross"

        completed_closes = [float(b[4]) for b in reg_candles[:-1]]
        rsi_val = compute_rsi(completed_closes, period=14)
        macd_vals = compute_macd(
            completed_closes,
            fast_period=ORB_MACD_FAST,
            slow_period=ORB_MACD_SLOW,
            signal_period=ORB_MACD_SIGNAL,
        )
        macd_line = float(macd_vals["macd"]) if macd_vals else None
        macd_signal = float(macd_vals["signal"]) if macd_vals else None
        macd_hist = float(macd_vals["histogram"]) if macd_vals else None
        macd_bullish = bool(macd_vals and macd_line is not None and macd_signal is not None and macd_line > macd_signal)

        st = compute_supertrend(reg_candles[:-1], period=ORB_SUPERTREND_PERIOD, multiplier=ORB_SUPERTREND_MULT)
        st_buy = bool(st and int(st.get("direction", 0)) == 1)
        psar = compute_parabolic_sar(
            reg_candles[:-1], af_start=ORB_PSAR_AF_START, af_step=ORB_PSAR_AF_STEP, af_max=ORB_PSAR_AF_MAX
        )
        psar_up = bool(psar and int(psar.get("direction", 0)) == 1)

        vwap_val = compute_vwap(reg_candles[:-1])
        vwap_ok = bool(vwap_val is not None and s_close > vwap_val)

        # Volume/buyer-pressure proxy from candles (Termux-safe, no extra broker depth dependency):
        # current bar volume vs average of previous 10 completed bars.
        prior_vols = [float(b[5]) for b in reg_candles[:-2][-10:] if float(b[5]) > 0]
        avg_prior_vol = (sum(prior_vols) / len(prior_vols)) if prior_vols else 0.0
        vol_ratio = (float(s_vol) / avg_prior_vol) if avg_prior_vol > 0 else 1.0
        cond_vol = bool(float(s_vol) > 0 and vol_ratio >= ORB_MIN_VOLUME_RATIO)

        cond_rsi = bool(rsi_val is not None and ORB_RSI_MIN <= rsi_val <= ORB_RSI_MAX)
        cond_macd = macd_bullish
        cond_trend = bool(st_buy or psar_up)  # Supertrend BUY or Parabolic SAR uptrend
        cond_vwap = vwap_ok
        cond_count = sum([cond_rsi, cond_macd, cond_trend, cond_vwap, cond_vol])
        if cond_count < max(1, ORB_ENTRY_MIN_CONDITIONS):
            return None, f"orb_conditions_{cond_count}_of_5"

        # Optional 10-minute trend confirmation from locally aggregated 5m bars.
        # Off by default; when enabled it is an extra gate, not a 6th condition.
        trend10_note = "off"
        if ORB_TREND_CONFIRM:
            ten_bars = resample_five_to_ten(reg_candles[:-1])
            if len(ten_bars) < max(2, ORB_TREND_MIN_BARS):
                logger.info(
                    f"Entry rejected {symbol}: orb_10m_trend_unavailable "
                    f"(ten_min_bars={len(ten_bars)})"
                )
                return None, "orb_10m_trend_unavailable"
            last10, prev10 = ten_bars[-1], ten_bars[-2]
            trend10_ok = (
                float(last10[4]) > float(last10[1])
                and float(last10[4]) > float(prev10[4])
            )
            trend10_note = "bull" if trend10_ok else "bear"
            if not trend10_ok:
                logger.info(
                    f"Entry rejected {symbol}: orb_10m_trend_bearish "
                    f"(10m close={float(last10[4]):.2f} open={float(last10[1]):.2f} "
                    f"prev_close={float(prev10[4]):.2f})"
                )
                return None, "orb_10m_trend_bearish"

        # Entry at next bar open / market price
        if entry_price <= 0:
            entry_price = float(reg_candles[-1][4])
        fill_price = round(entry_price * (1.0 + slippage_pct / 100.0), 2) if slippage_pct else round(entry_price, 2)
        # Reject fills that are already too far above ORH (late chase).
        if not orb_entry_within_extension(fill_price, orh, ORB_MAX_BREAKOUT_EXTENSION_PCT):
            max_entry = orh * (1.0 + ORB_MAX_BREAKOUT_EXTENSION_PCT / 100.0)
            logger.info(
                f"Entry rejected {symbol}: orb_breakout_extended "
                f"(ORH={orh:.2f} max_entry={max_entry:.2f} fill={fill_price:.2f} "
                f"extension={_compute_pct_change(orh, fill_price):+.2f}% > "
                f"{ORB_MAX_BREAKOUT_EXTENSION_PCT:.2f}%)"
            )
            return None, "orb_breakout_extended"
        # slippage guard vs signal close
        if s_close > 0:
            slip_guard_pct = ((fill_price - s_close) / s_close) * 100.0
            if slip_guard_pct > ORB_MAX_ENTRY_SLIPPAGE_PCT:
                return None, "entry_slippage_too_high"
        else:
            slip_guard_pct = 0.0

        stop_loss = round(orl, 2)
        risk_per_share = fill_price - stop_loss
        if risk_per_share <= 0:
            return None, "invalid_orb_risk"

        # position sizing: min(floor(75/risk), floor(max_notional/entry))
        qty_risk = int(ORB_RISK_PER_TRADE_INR // risk_per_share) if risk_per_share > 0 else 0
        qty_notional = int(ORB_MAX_NOTIONAL_PER_TRADE_INR // fill_price) if fill_price > 0 else 0
        qty = max(0, min(qty_risk, qty_notional))
        if qty < MIN_AFFORDABLE_SHARES:
            return None, "insufficient_budget_or_qty"

        exposure = round(fill_price * qty, 2)
        effective_budget = round(exposure / max(LEVERAGE, 1.0), 2)
        # No target exit in ORB spec; exits are SL/ORL, condition-triggered exit, or 15:10 squareoff.
        target_price = 0.0
        vwap_ext_pct = _compute_pct_change(vwap_val, fill_price) if vwap_val else 0.0

        rsi_str = f"{rsi_val:.1f}" if rsi_val is not None else "n/a"
        vwap_str = f"₹{vwap_val:.2f}({vwap_ext_pct:+.2f}%)" if vwap_val is not None else "n/a"
        macd_str = (
            f"{'bull' if macd_bullish else 'bear'}:{macd_line:.3f}/{macd_signal:.3f}({(macd_hist or 0):+.3f})"
            if macd_vals else "n/a"
        )
        st_str = f"{'BUY' if st_buy else 'SELL'}@{st.get('value')}" if st else "n/a"
        psar_str = f"{'UP' if psar_up else 'DOWN'}@{psar.get('value')}" if psar else "n/a"
        cond_str = f"rsi={int(cond_rsi)} macd={int(cond_macd)} trend={int(cond_trend)} vwap={int(cond_vwap)} vol={int(cond_vol)} ({cond_count}/5)"

        candidate = {
            "symbol": symbol,
            "exchange": exch,
            "token": token,
            "sector": sector,
            "interval": candle_interval,
            "sector_pct": round(sector_pct, 2),
            "is_momentum": bool(ignore_sector_filter),
            "gap_pct": 0.0,
            "top_wick_ratio": 0.0,
            "breakout_pct": round(_compute_pct_change(orh, s_close), 3),
            "rsi": rsi_val,
            "vol_ratio": round(vol_ratio, 2),
            "vwap": vwap_val,
            "vwap_ext_pct": round(vwap_ext_pct, 2),
            "macd_line": round(macd_line, 4) if macd_line is not None else None,
            "macd_signal": round(macd_signal, 4) if macd_signal is not None else None,
            "macd_hist": round(macd_hist, 4) if macd_hist is not None else None,
            "macd_state": "bullish" if macd_bullish else "bearish_or_unavailable",
            "entry_price": round(fill_price, 2),
            "stop_loss": stop_loss,
            "target_price": target_price,
            "qty": qty,
            "effective_budget": round(effective_budget, 2),
            "exposure": round(exposure, 2),
            "risk_per_share": round(risk_per_share, 4),
            "atr": None,
            "expected_net": 0.0,
            "est_charges": round(estimate_mis_charges(fill_price, target_price, qty), 2),
            "strategy": "orb",
            "volume": int(float(s_vol)) if float(s_vol) > 0 else 0,
            "confidence_score": round((float(cond_count) / 5.0) * 100.0, 2),
            "confidence_label": f"ORB-{cond_count}/5",
            "confidence_breakdown": {"rsi": cond_rsi, "macd": cond_macd, "trend": cond_trend, "vwap": cond_vwap, "volume": cond_vol},
            "orh": round(orh, 2),
            "orl": round(orl, 2),
            "supertrend": st_str,
            "parabolic_sar": psar_str,
            "signal_close": round(s_close, 2),
            "signal_high": round(s_high, 2),
            "entry_slippage_pct": round(slip_guard_pct, 4),
            "entry_conditions": cond_str,
            "trend_10m": trend10_note,
            "reason": (
                f"ORB {candle_interval} sec={sector}({sector_pct:+.2f}%) "
                f"high={s_high:.2f}>ORH={orh:.2f} close={s_close:.2f} ORL={orl:.2f} "
                f"rsi={rsi_str} macd={macd_str} st={st_str} psar={psar_str} vwap={vwap_str} vol={vol_ratio:.2f}x "
                f"trend10={trend10_note} | {cond_str}"
            ),
        }
        return candidate, "ok"

    if not ignore_sector_filter and sector_pct < MIN_SECTOR_INDEX_PCT:
        return None, "sector_below_threshold"

    if IMPROVED_STRATEGY and nifty_pct is not None and nifty_pct < IMPROVED_NIFTY_MIN_PCT:
        return None, "nifty_bearish"
    if (
        IMPROVED_STRATEGY
        and not ignore_sector_filter
        and sector_pct < IMPROVED_MIN_SECTOR_PCT
    ):
        return None, "sector_momentum_weak"

    reg_candles = filter_regular_session_candles(intraday_candles)
    if len(reg_candles) < 3:
        return None, "stock_candles_unavailable"

    signal_bar = reg_candles[-2]
    try:
        signal_dt = _parse_candle_dt(signal_bar[0])
        if signal_dt.time() < SIGNAL_MIN_BAR_TIME:
            return None, "preopen_or_opening_spike_skip"
    except Exception:
        pass

    day_open = float(reg_candles[0][1])
    gap_pct = 0.0
    if prev_close is not None and prev_close > 0:
        gap_pct = _compute_pct_change(prev_close, day_open)
        if abs(gap_pct) > MAX_GAP_PCT:
            return None, "gap_exceeds_max"

    prev_bar = reg_candles[-3]
    _, s_open, s_high, s_low, s_close, s_vol = signal_bar
    s_open, s_high, s_low, s_close, s_vol = (
        float(s_open),
        float(s_high),
        float(s_low),
        float(s_close),
        float(s_vol),
    )
    prev_high = float(prev_bar[2])

    if s_close <= s_open:
        return None, "candle_not_bullish"

    candle_range = s_high - s_low
    if candle_range <= 0:
        return None, "flat_candle"

    top_wick_ratio = (s_high - s_close) / candle_range
    if top_wick_ratio > MAX_TOP_WICK_RATIO:
        return None, "top_wick_too_large"

    if s_close <= prev_high:
        return None, "no_breakout"
    breakout_pct = _compute_pct_change(prev_high, s_close)
    if breakout_pct < MIN_BREAKOUT_PCT:
        return None, "weak_breakout"

    # Volume confirmation against recent completed bars
    if s_vol < MIN_BAR_VOLUME:
        return None, "low_volume"
    prior_vols = [float(b[5]) for b in reg_candles[:-2][-10:] if float(b[5]) > 0]
    vol_ratio = 1.0
    if prior_vols:
        avg_vol = sum(prior_vols) / len(prior_vols)
        if avg_vol > 0:
            vol_ratio = s_vol / avg_vol
            if vol_ratio < MIN_VOLUME_RATIO:
                return None, "volume_below_avg"

    # RSI filter (avoid weak drift and overbought peak chasing)
    completed_closes = [float(b[4]) for b in reg_candles[:-1]]
    rsi_val = compute_rsi(completed_closes, period=14)
    if rsi_val is not None:
        if rsi_val < MIN_RSI:
            return None, "rsi_too_low"
        if rsi_val > MAX_RSI:
            return None, "rsi_overbought_peak"

    if entry_price <= 0:
        entry_price = float(reg_candles[-1][4])

    # MACD entry rule:
    #   1. MACD line is already bullish (above the signal line), OR
    #   2. MACD is slightly below the signal line but rising and closing the
    #      gap, i.e. it is approaching a bullish crossover.
    macd_vals = compute_macd(completed_closes)
    if macd_vals is None:
        return None, "macd_unavailable"
    macd_line = float(macd_vals["macd"])
    macd_signal = float(macd_vals["signal"])
    macd_hist = float(macd_vals["histogram"])
    prev_hist = float(macd_vals["prev_histogram"])
    prev_macd = float(macd_vals["prev_macd"])
    if MACD_REQUIRE_POSITIVE_LINE and macd_line <= 0:
        return None, "macd_below_zero"

    macd_allowed, macd_state = _macd_entry_signal(
        macd_line, macd_signal, macd_hist, prev_hist, prev_macd, entry_price
    )
    if not macd_allowed:
        return None, "macd_not_bullish"

    # VWAP price-action & peak-extension guard
    vwap_val = compute_vwap(reg_candles[:-1])
    vwap_ext_pct = 0.0
    if vwap_val is not None and vwap_val > 0:
        if entry_price < vwap_val:
            return None, "price_below_vwap"
        vwap_ext_pct = _compute_pct_change(vwap_val, entry_price)
        if vwap_ext_pct > MAX_VWAP_EXT_PCT:
            return None, "extended_above_vwap_peak"

    # Model the fill price (slippage is only non-zero in backtests).
    fill_price = (
        round(entry_price * (1.0 + slippage_pct / 100.0), 2)
        if slippage_pct
        else entry_price
    )
    atr_val = compute_atr(reg_candles[:-1], IMPROVED_ATR_PERIOD)

    # Anti-chase guard: do not buy after a large run-up in the last few bars.
    if IMPROVED_STRATEGY and atr_val and atr_val > 0:
        lookback = max(1, IMPROVED_MAX_CHASE_LOOKBACK)
        recent_lows = [float(b[3]) for b in reg_candles[:-1][-lookback:]]
        if recent_lows:
            runup = fill_price - min(recent_lows)
            if runup > IMPROVED_MAX_CHASE_ATR * atr_val:
                return None, "chasing_extended"

    confidence = score_signal_components(
        rsi=rsi_val,
        macd_line=macd_line,
        macd_signal=macd_signal,
        macd_hist=macd_hist,
        prev_hist=prev_hist,
        macd_state=macd_state,
        vwap_ext_pct=vwap_ext_pct,
        price_above_vwap=(vwap_val is not None and entry_price >= vwap_val),
        vol_ratio=vol_ratio,
        breakout_pct=breakout_pct,
        sector_pct=sector_pct,
        nifty_pct=nifty_pct,
    )
    min_conf = IMPROVED_MIN_SIGNAL_CONFIDENCE if IMPROVED_STRATEGY else MIN_SIGNAL_CONFIDENCE
    if min_conf > 0 and float(confidence["score"]) < min_conf:
        return None, "confidence_below_threshold"

    if IMPROVED_STRATEGY:
        stop_loss, target_price, risk_per_share = _improved_stop_target(
            fill_price, atr_val, s_low
        )
        qty, effective_budget, exposure = _improved_order_qty(
            fill_price,
            stop_loss,
            committed_margin=state.committed_margin(LEVERAGE),
        )
        if qty < MIN_AFFORDABLE_SHARES:
            return None, "insufficient_budget_or_qty"
        # Skip setups whose target does not clear transaction costs by enough.
        target_gross = (target_price - fill_price) * qty
        round_trip_charges = estimate_mis_charges(fill_price, target_price, qty)
        expected_net = target_gross - round_trip_charges
        if expected_net < IMPROVED_MIN_NET_PROFIT_MULT * max(round_trip_charges, 1.0):
            return None, "target_below_costs"
    else:
        risk_per_share = max(fill_price - s_low, fill_price * STOP_LOSS_MIN_PCT)
        target_per_share = max(MIN_TARGET_PER_SHARE, risk_per_share * TARGET_RR_MULTIPLE)
        stop_loss = round(fill_price - risk_per_share, 2)
        target_price = round(fill_price + target_per_share, 2)
        qty, effective_budget, exposure = calculate_order_qty(
            smart_api=smart_api,
            ltp=fill_price,
            logger=logger,
            budget=DAILY_BUDGET_INR,
            leverage=LEVERAGE,
            min_shares=MIN_AFFORDABLE_SHARES,
            dry_run=dry_run,
            committed_margin=state.committed_margin(LEVERAGE),
            max_per_trade_budget=MAX_CAPITAL_PER_TRADE_INR,
        )
        if qty < MIN_AFFORDABLE_SHARES:
            return None, "insufficient_budget_or_qty"
        expected_net = (target_price - fill_price) * qty - estimate_mis_charges(
            fill_price, target_price, qty
        )
        round_trip_charges = estimate_mis_charges(fill_price, target_price, qty)

    rsi_str = f"{rsi_val:.1f}" if rsi_val is not None else "n/a"
    vwap_str = f"₹{vwap_val:.2f}({vwap_ext_pct:+.2f}%)" if vwap_val is not None else "n/a"
    macd_str = f"{macd_state}:{macd_line:.2f}/{macd_signal:.2f}({macd_hist:+.2f})"
    candidate = {
        "symbol": symbol,
        "exchange": exch,
        "token": token,
        "sector": sector,
        "interval": candle_interval,
        "sector_pct": round(sector_pct, 2),
        "is_momentum": bool(ignore_sector_filter),
        "gap_pct": round(gap_pct, 2),
        "top_wick_ratio": round(top_wick_ratio, 3),
        "breakout_pct": round(breakout_pct, 3),
        "rsi": rsi_val,
        "vol_ratio": round(vol_ratio, 2),
        "vwap": vwap_val,
        "vwap_ext_pct": round(vwap_ext_pct, 2),
        "macd_line": round(macd_line, 4),
        "macd_signal": round(macd_signal, 4),
        "macd_hist": round(macd_hist, 4),
        "macd_state": macd_state,
        "entry_price": round(fill_price, 2),
        "stop_loss": stop_loss,
        "target_price": target_price,
        "qty": qty,
        "effective_budget": round(effective_budget, 2),
        "exposure": round(exposure, 2),
        "risk_per_share": round(risk_per_share, 4),
        "atr": atr_val,
        "expected_net": round(expected_net, 2),
        "est_charges": round(round_trip_charges, 2),
        "strategy": "improved" if IMPROVED_STRATEGY else "existing",
        "volume": int(s_vol),
        "confidence_score": confidence["score"],
        "confidence_label": confidence["label"],
        "confidence_breakdown": confidence["breakdown"],
        "reason": (
            f"{candle_interval} sec={sector}({sector_pct:+.2f}%)"
            + (" mom=1" if ignore_sector_filter else "")
            + (" improved=1" if IMPROVED_STRATEGY else "")
            + f" gap={gap_pct:+.2f}% "
            f"rsi={rsi_str} macd={macd_str} vol={vol_ratio:.1f}x "
            f"vwap={vwap_str} brk>{prev_high:.2f}({breakout_pct:+.2f}%)"
            + (f" atr={atr_val:.2f}" if atr_val else "")
            + f" conf={confidence['score']:.0f}({confidence['label']})"
        ),
    }
    return candidate, "ok"


def evaluate_stock_candidate(
    symbol: str,
    sector: str,
    exch: str,
    token: str,
    sector_pct: float,
    now_ist: datetime,
    bucket: str,
    candle_interval: str,
    candle_fetcher: PacedCandleFetcher,
    smart_api: Any,
    state: DailyTradeState,
    logger: logging.Logger,
    dry_run: bool,
    quote: Optional[Dict[str, Any]] = None,
    ignore_sector_filter: bool = False,
    nifty_pct: Optional[float] = None,
) -> Tuple[Optional[Dict[str, Any]], str]:
    """Fetch live intraday candles and evaluate a stock candidate.

    When a batch quote is available its previous-day close is used for the gap
    calculation, which avoids an extra ONE_DAY candle request per symbol.
    """
    if not ignore_sector_filter and sector_pct < MIN_SECTOR_INDEX_PCT:
        return None, "sector_below_threshold"

    prev_close = _quote_float(quote, "close")
    if prev_close is None:
        from_daily = (now_ist - timedelta(days=7)).strftime("%Y-%m-%d 09:15")
        to_daily = (now_ist - timedelta(days=1)).strftime("%Y-%m-%d 15:30")
        daily_candles = candle_fetcher.fetch(
            {
                "exchange": exch,
                "symboltoken": token,
                "interval": "ONE_DAY",
                "fromdate": from_daily,
                "todate": to_daily,
            },
            cache_key=(f"{token}_1D", now_ist.strftime("%Y-%m-%d")),
            use_cache=True,
        )
        prev_close = float(daily_candles[-1][4]) if daily_candles else None

    intraday_candles = candle_fetcher.fetch(
        {
            "exchange": exch,
            "symboltoken": token,
            "interval": candle_interval,
            "fromdate": f"{now_ist.strftime('%Y-%m-%d')} 09:15",
            "todate": now_ist.strftime("%Y-%m-%d %H:%M"),
        },
        cache_key=(f"{token}_{candle_interval}", bucket),
        use_cache=True,
    )
    if not intraday_candles or len(intraday_candles) < 3:
        return None, "stock_candles_unavailable"

    live_ltp = _quote_float(quote, "ltp")
    if live_ltp is None or live_ltp <= 0:
        live_ltp = fetch_ltp_safe(smart_api, exch, symbol, token, logger)
    entry_price = live_ltp if (live_ltp and live_ltp > 0) else float(intraday_candles[-1][4])
    return evaluate_candle_bars(
        symbol=symbol,
        sector=sector,
        exch=exch,
        token=token,
        sector_pct=sector_pct,
        candle_interval=candle_interval,
        intraday_candles=intraday_candles,
        prev_close=prev_close,
        entry_price=entry_price,
        smart_api=smart_api,
        state=state,
        logger=logger,
        dry_run=dry_run,
        ignore_sector_filter=ignore_sector_filter,
        nifty_pct=nifty_pct,
    )


class RuntimeContext:
    """Shared thread-safe state exposed to the HTTP browser dashboard."""

    def __init__(self, state: DailyTradeState, logger: logging.Logger) -> None:
        self.lock = threading.RLock()
        self.state = state
        self.logger = logger
        self.smart_api: Any = None
        self.client_code: str = "OFFLINE"
        self.dry_run: bool = DRY_RUN
        self.mode: str = "LIVE"  # LIVE | SIMULATION
        self.email_reporter: Optional["EmailReporter"] = None
        self.phase: str = "STARTING"
        self.active_interval: str = "-"
        self.cycle: int = 0
        self.scans_completed: int = 0
        self.last_scan_time: Optional[str] = None
        self.skips_by_reason: Dict[str, int] = {}
        self.scan_events: List[Dict[str, Any]] = []  # recent pick/reject decisions for reporting
        self.sector_changes: Dict[str, float] = {}
        self.rl_learner = ReinforcementLearner(logger) if ENABLE_RL else None
        self.current_params = {
            'MIN_RSI': MIN_RSI,
            'MAX_RSI': MAX_RSI,
            'MIN_VOLUME_RATIO': MIN_VOLUME_RATIO,
            'MAX_GAP_PCT': MAX_GAP_PCT,
            'MAX_TOP_WICK_RATIO': MAX_TOP_WICK_RATIO,
        }
        self.broker_snapshot: Dict[str, Any] = {
            "fetched_at": None,
            "connected": False,
            "holdings": [],
            "holdings_summary": {},
            "positions": [],
            "funds": {},
            "error": None,
        }
        self.last_broker_refresh_ts: float = 0.0
        self.rate_limit_info: Optional[str] = None
        self.cooldown_remaining_sec: int = 0
        self.llm_calls_today: int = 0
        self.llm_cooldown_sec: int = 0
        self.squareoff_requested: bool = False
        self.candle_fetcher: Any = None

    def refresh_broker_now(self) -> Dict[str, Any]:
        with self.lock:
            api = self.smart_api
            logger = self.logger
        snap = fetch_broker_snapshot(api, logger)
        with self.lock:
            self.broker_snapshot = snap
            self.last_broker_refresh_ts = time.monotonic()
            return dict(snap)

    def record_scan_event(self, event: Dict[str, Any], max_items: int = 200) -> None:
        """Store recent pick/rejection decisions for dashboard/email reporting (no trading impact)."""
        ev = dict(event)
        ev.setdefault("time", datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S IST"))
        with self.lock:
            self.scan_events.append(ev)
            if len(self.scan_events) > max_items:
                self.scan_events = self.scan_events[-max_items:]

    def to_api_payload(self) -> Dict[str, Any]:
        with self.lock:
            return {
                "server_time_ist": datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S IST"),
                "client_code": self.client_code,
                "dry_run": self.dry_run,
                "phase": self.phase,
                "active_interval": self.active_interval,
                "cycle": self.cycle,
                "scans_completed": self.scans_completed,
                "last_scan_time": self.last_scan_time,
                "config": {
                    "daily_budget_inr": DAILY_BUDGET_INR,
                    "leverage": LEVERAGE,
                    "max_trades_per_day": "UNLIMITED" if MAX_TRADES_PER_DAY <= 0 else MAX_TRADES_PER_DAY,
                    "max_concurrent_positions": MAX_CONCURRENT_POSITIONS,
                    "scan_schedule": "5m (09:15-11:15, 13:15-15:15) | 15m (11:15-13:15)",
                    "squareoff_time": SQUAREOFF_TIME.strftime("%H:%M IST"),
                    "max_llm_calls_per_day": MAX_LLM_CALLS_PER_DAY,
                },
                "summary": self.state.summary_stats(),
                "open_positions": self.state.open_positions_snapshot(),
                "closed_trades": list(reversed(self.state.closed_trades_snapshot())),
                "sector_changes": dict(self.sector_changes),
                "skips_by_reason": dict(self.skips_by_reason),
                "scan_events": list(reversed(self.scan_events[-60:])),
                "broker": dict(self.broker_snapshot),
                "rate_limit_info": self.rate_limit_info,
                "cooldown_remaining_sec": self.cooldown_remaining_sec,
                "llm_calls_today": self.llm_calls_today,
                "llm_cooldown_sec": self.llm_cooldown_sec,
                "logs": MEMORY_LOG_HANDLER.tail(80),
            }


DASHBOARD_HTML = """<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>AngelOne MIS Dashboard</title>
  <style>
    :root {
      --bg: #0f172a; --card: #1e293b; --border: #334155;
      --text: #e2e8f0; --muted: #94a3b8; --green: #22c55e;
      --red: #ef4444; --amber: #f59e0b; --blue: #38bdf8;
    }
    * { box-sizing: border-box; }
    body { margin: 0; font-family: system-ui, -apple-system, sans-serif; background: var(--bg); color: var(--text); padding: 14px; }
    h1 { margin: 0 0 6px; font-size: 1.25rem; }
    h2 { margin: 0 0 10px; font-size: 1rem; color: var(--blue); }
    .topbar { display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 10px; margin-bottom: 14px; }
    .meta { color: var(--muted); font-size: 0.85rem; }
    .badge { display: inline-block; padding: 3px 8px; border-radius: 999px; font-size: 0.75rem; font-weight: 600; background: #334155; }
    .badge.dry { background: #78350f; color: #fde68a; }
    .badge.live { background: #14532d; color: #bbf7d0; }
    .actions { display: flex; gap: 8px; flex-wrap: wrap; }
    button { background: #2563eb; color: #fff; border: 0; padding: 8px 12px; border-radius: 8px; font-size: 0.85rem; cursor: pointer; }
    button.danger { background: #dc2626; }
    button:disabled { opacity: 0.5; cursor: not-allowed; }
    .grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(150px, 1fr)); gap: 10px; margin-bottom: 14px; }
    .card { background: var(--card); border: 1px solid var(--border); border-radius: 10px; padding: 12px; margin-bottom: 14px; }
    .stat-label { color: var(--muted); font-size: 0.78rem; }
    .stat-val { font-size: 1.15rem; font-weight: 700; margin-top: 4px; }
    .pos { color: var(--green); }
    .neg { color: var(--red); }
    .warn { color: var(--amber); }
    .table-wrap { overflow-x: auto; }
    table { width: 100%; border-collapse: collapse; font-size: 0.84rem; }
    th, td { text-align: left; padding: 7px 8px; border-bottom: 1px solid var(--border); white-space: nowrap; }
    th { color: var(--muted); font-weight: 600; }
    .logs { background: #020617; border: 1px solid var(--border); border-radius: 8px; padding: 10px; font-family: ui-monospace, monospace; font-size: 0.76rem; max-height: 260px; overflow-y: auto; white-space: pre-wrap; line-height: 1.4; }
    .chips { display: flex; flex-wrap: wrap; gap: 6px; }
    .chip { background: #0f172a; border: 1px solid var(--border); border-radius: 6px; padding: 4px 8px; font-size: 0.78rem; }
  </style>
</head>
<body>
  <div class="topbar">
    <div>
      <h1>AngelOne MIS Intraday Agent</h1>
      <div class="meta" id="metaLine">Loading...</div>
    </div>
    <div class="actions">
      <button onclick="refreshBroker()">Refresh Holdings &amp; Positions</button>
      <button class="danger" onclick="squareoffAll()">Square Off Script Positions</button>
    </div>
  </div>

  <div class="grid" id="summaryCards"></div>

  <div class="card">
    <h2>Active Script Positions (MIS)</h2>
    <div class="table-wrap" id="openPositions"></div>
  </div>

  <div class="card">
    <h2>Detailed Entry &amp; Exit Summary (Today)</h2>
    <div class="table-wrap" id="closedTrades"></div>
  </div>

  <div class="card">
    <h2>Broker Current Holdings (Angel One)</h2>
    <div class="meta" id="holdingsMeta" style="margin-bottom:8px;"></div>
    <div class="table-wrap" id="brokerHoldings"></div>
  </div>

  <div class="card">
    <h2>Broker Positions (Angel One)</h2>
    <div class="table-wrap" id="brokerPositions"></div>
  </div>

  <div class="card">
    <h2>Sector Moves &amp; Scan Skip Reasons</h2>
    <div class="chips" id="sectorChips" style="margin-bottom:10px;"></div>
    <div class="chips" id="skipChips"></div>
  </div>

  <div class="card">
    <h2>Entry Condition Failures (09:40-10:30, 3m/5m)</h2>
    <div class="meta" style="margin-bottom:8px;">Shows per-condition PASS/FAIL for candidate entry checks in the 09:40-10:30 window.</div>
    <div class="table-wrap" id="entryFailures"></div>
  </div>

  <div class="card">
    <h2>Live Execution Logs</h2>
    <div class="logs" id="logsBox"></div>
  </div>

<script>
function fmtNum(v, prefix = '') {
  if (v === null || v === undefined || v === '') return '-';
  const n = Number(v);
  if (Number.isNaN(n)) return String(v);
  return prefix + n.toFixed(2);
}
function pnlClass(v) {
  const n = Number(v || 0);
  return n > 0 ? 'pos' : (n < 0 ? 'neg' : '');
}
function esc(s) {
  return String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
}

function renderTable(headers, rows, emptyMsg) {
  if (!rows.length) return `<div class="meta">${esc(emptyMsg)}</div>`;
  let html = '<table><thead><tr>' + headers.map(h => `<th>${esc(h)}</th>`).join('') + '</tr></thead><tbody>';
  for (const row of rows) {
    html += '<tr>' + row.map(cell => `<td>${cell}</td>`).join('') + '</tr>';
  }
  return html + '</tbody></table>';
}

async function fetchStatus() {
  try {
    const res = await fetch('/api/status');
    const d = await res.json();
    const s = d.summary || {};
    const funds = (d.broker && d.broker.funds) || {};
    const modeBadge = d.dry_run
      ? '<span class="badge dry">DRY_RUN (PAPER)</span>'
      : '<span class="badge live">LIVE ORDERS</span>';
    const rl = d.cooldown_remaining_sec > 0
      ? ` | <span class="warn">Rate-limit cooldown: ${d.cooldown_remaining_sec}s</span>` : '';

    document.getElementById('metaLine').innerHTML =
      `${modeBadge} Client: <b>${esc(d.client_code)}</b> | Phase: <b>${esc(d.phase)}</b> (${esc(d.active_interval || '-')}) | ` +
      `Schedule: ${esc(d.config.scan_schedule)} | Time: ${esc(d.server_time_ist)} | ` +
      `Scans: ${d.scans_completed} (Last: ${esc(d.last_scan_time || '-')}) | ` +
      `LLM: ${d.llm_calls_today || 0}/${d.config.max_llm_calls_per_day}${rl}`;

    const cards = [
      ['Trades Today', `${s.total_trades || 0} <span class="meta">(${s.closed_count || 0} closed / ${s.open_count || 0} open)</span>`],
      ['Max Trades / Day', esc(d.config.max_trades_per_day)],
      ['Win / Loss', `<span class="pos">${s.wins || 0}W</span> / <span class="neg">${s.losses || 0}L</span>`],
      ['Realized Net P&L', `<span class="${pnlClass(s.net_pnl)}">${fmtNum(s.net_pnl, '₹')}</span>`],
      ['Unrealized P&L', `<span class="${pnlClass(s.unrealized_pnl)}">${fmtNum(s.unrealized_pnl, '₹')}</span>`],
      ['Est. Charges', fmtNum(s.estimated_charges, '₹')],
      ['Broker Cash', (funds.availablecash !== undefined && funds.availablecash !== null && funds.availablecash !== '') ? fmtNum(funds.availablecash, '₹') : ((funds.net !== undefined && funds.net !== null && funds.net !== '') ? fmtNum(funds.net, '₹') : '-')],
      ['Budget / Leverage', `₹${d.config.daily_budget_inr} (${d.config.leverage}x)`],
    ];
    document.getElementById('summaryCards').innerHTML = cards.map(
      ([lbl, val]) => `<div class="card" style="margin:0;"><div class="stat-label">${lbl}</div><div class="stat-val">${val}</div></div>`
    ).join('');

    const openRows = (d.open_positions || []).map(p => [
      esc(p.trade_id), esc(p.symbol), esc(p.sector), esc(p.qty),
      esc(p.entry_time), fmtNum(p.entry_price, '₹'), fmtNum(p.ltp, '₹'),
      fmtNum(p.target_price, '₹'), fmtNum(p.stop_loss, '₹'),
      `<span class="${pnlClass(p.unrealized_pnl)}">${fmtNum(p.unrealized_pnl, '₹')} (${fmtNum(p.unrealized_pnl_pct)}%)</span>`,
      esc(p.entry_reason)
    ]);
    document.getElementById('openPositions').innerHTML = renderTable(
      ['ID', 'Symbol', 'Sector', 'Qty', 'Entry Time', 'Entry', 'LTP', 'Target', 'SL', 'Unrealized P&L', 'Entry Reason'],
      openRows,
      'No open script positions.'
    );

    const closedRows = (d.closed_trades || []).map(t => [
      esc(t.trade_id), esc(t.symbol), esc(t.mode), esc(t.qty),
      `${esc(t.entry_time)} @ ${fmtNum(t.entry_price, '₹')}`,
      `${esc(t.exit_time)} @ ${fmtNum(t.exit_price, '₹')}`,
      `${esc(t.holding_minutes)}m`,
      esc(t.exit_reason),
      fmtNum(t.gross_pnl, '₹'),
      fmtNum(t.estimated_charges, '₹'),
      `<span class="${pnlClass(t.net_pnl)}">${fmtNum(t.net_pnl, '₹')} (${fmtNum(t.net_pnl_pct)}%)</span>`,
      esc(t.entry_reason)
    ]);
    document.getElementById('closedTrades').innerHTML = renderTable(
      ['ID', 'Symbol', 'Mode', 'Qty', 'Entry', 'Exit', 'Held', 'Exit Reason', 'Gross', 'Charges', 'Net P&L', 'Entry Signal'],
      closedRows,
      'No completed trades today yet.'
    );

    const b = d.broker || {};
    const hs = b.holdings_summary || {};
    const openBrokerIntraday = (b.positions || []).filter(
      p => ['INTRADAY', 'MIS'].includes(String(p.product || '').toUpperCase()) && Number(p.netqty || 0) !== 0
    );
    const intradayAlert = openBrokerIntraday.length
      ? `<div style="margin-bottom:8px;color:#fca5a5;font-weight:600;">WARNING: ${openBrokerIntraday.length} open broker INTRADAY position(s) — close before 15:15 IST to avoid auto-squareoff charges!</div>`
      : '';
    document.getElementById('holdingsMeta').innerHTML =
      intradayAlert +
      `Fetched: ${esc(b.fetched_at || 'never')} | Connected: ${b.connected ? 'Yes' : 'No'}` +
      (hs.total_value !== undefined ? ` | Total Value: ${fmtNum(hs.total_value, '₹')} | Total P&L: <span class="${pnlClass(hs.total_pnl)}">${fmtNum(hs.total_pnl, '₹')}</span>` : '') +
      (b.error ? ` | <span class="warn">${esc(b.error)}</span>` : '');

    const hRows = (b.holdings || []).map(h => [
      esc(h.symbol), esc(h.exchange), esc(h.quantity), fmtNum(h.avg_price, '₹'),
      fmtNum(h.ltp, '₹'),
      `<span class="${pnlClass(h.pnl)}">${fmtNum(h.pnl, '₹')} (${fmtNum(h.pnl_pct)}%)</span>`,
      esc(h.product)
    ]);
    document.getElementById('brokerHoldings').innerHTML = renderTable(
      ['Symbol', 'Exch', 'Qty', 'Avg Price', 'LTP', 'P&L', 'Product'],
      hRows,
      'No holdings returned (or broker not connected).'
    );

    const pRows = (b.positions || []).map(p => [
      esc(p.symbol), esc(p.exchange), esc(p.product), esc(p.netqty),
      fmtNum(p.buyavg, '₹'), fmtNum(p.sellavg, '₹'), fmtNum(p.ltp, '₹'),
      `<span class="${pnlClass(p.pnl)}">${fmtNum(p.pnl, '₹')}</span>`
    ]);
    document.getElementById('brokerPositions').innerHTML = renderTable(
      ['Symbol', 'Exch', 'Product', 'Net Qty', 'Buy Avg', 'Sell Avg', 'LTP', 'P&L'],
      pRows,
      'No open/closed broker positions today.'
    );

    const sectors = Object.entries(d.sector_changes || {});
    document.getElementById('sectorChips').innerHTML = sectors.length
      ? sectors.map(([k, v]) => `<span class="chip">${esc(k)}: <b class="${pnlClass(v)}">${fmtNum(v)}%</b></span>`).join('')
      : '<span class="meta">No sector readings yet.</span>';

    const skips = Object.entries(d.skips_by_reason || {});
    document.getElementById('skipChips').innerHTML = skips.length
      ? skips.map(([k, v]) => `<span class="chip">${esc(k)}: <b>${v}</b></span>`).join('')
      : '<span class="meta">No skips recorded yet.</span>';

    const events = (d.scan_events || []).filter(e => String(e.status || '').toUpperCase().includes('FAIL'));
    const failRows = events.slice(0, 30).map(e => {
      const details = e.condition_details || {};
      const condText = Object.keys(details).length
        ? Object.entries(details).map(([k,v]) => `${k}=${v.ok ? 'PASS' : 'FAIL'}`).join(', ')
        : '-';
      const failed = (e.failed_conditions || []).join(', ');
      return [
        esc(e.time || '-'),
        esc(e.symbol || '-'),
        esc(e.bucket || '-'),
        esc(e.price ?? '-'),
        `<span class="neg">${esc(failed || '-')}</span>`,
        esc(condText),
        esc(e.reason || '-'),
      ];
    });
    document.getElementById('entryFailures').innerHTML = renderTable(
      ['Time', 'Symbol', 'Window/Stage', 'Price', 'Failed Conditions', 'Per-Condition', 'Reason'],
      failRows,
      'No entry condition failures recorded in 09:40-10:30 window yet.'
    );

    const logsBox = document.getElementById('logsBox');
    const atBottom = logsBox.scrollTop + logsBox.clientHeight >= logsBox.scrollHeight - 25;
    logsBox.textContent = (d.logs || []).join('\\n');
    if (atBottom) logsBox.scrollTop = logsBox.scrollHeight;
  } catch (err) {
    document.getElementById('metaLine').textContent = 'Dashboard connection error: ' + err;
  }
}

async function refreshBroker() {
  await fetch('/api/refresh_broker', { method: 'POST' });
  await fetchStatus();
}

async function squareoffAll() {
  if (!confirm('Square off all open script-tracked MIS positions now?')) return;
  await fetch('/api/squareoff_all', { method: 'POST' });
  await fetchStatus();
}

fetchStatus();
setInterval(fetchStatus, 5000);
</script>
</body>
</html>
"""


def start_dashboard_server(
    ctx: RuntimeContext,
    host: str = DASHBOARD_HOST,
    port: int = DASHBOARD_PORT,
) -> Optional[ThreadingHTTPServer]:
    """Start a lightweight local HTTP dashboard server in a daemon thread."""

    class DashboardHandler(BaseHTTPRequestHandler):
        def _send_json(self, payload: Dict[str, Any], status: int = HTTPStatus.OK) -> None:
            body = json.dumps(payload).encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self) -> None:  # noqa: N802
            path = self.path.split("?", 1)[0]
            if path == "/" or path == "/index.html":
                body = DASHBOARD_HTML.encode("utf-8")
                self.send_response(HTTPStatus.OK)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
                return
            if path == "/api/status":
                self._send_json(ctx.to_api_payload())
                return
            self._send_json({"error": "Not found"}, status=HTTPStatus.NOT_FOUND)

        def do_POST(self) -> None:  # noqa: N802
            path = self.path.split("?", 1)[0]
            if path == "/api/refresh_broker":
                snap = ctx.refresh_broker_now()
                self._send_json({"ok": True, "broker": snap})
                return
            if path == "/api/squareoff_all":
                with ctx.lock:
                    ctx.squareoff_requested = True
                self._send_json({"ok": True, "message": "Square-off requested"})
                return
            self._send_json({"error": "Not found"}, status=HTTPStatus.NOT_FOUND)

        def log_message(self, format: str, *args: Any) -> None:  # noqa: A003
            return

    try:
        server = ThreadingHTTPServer((host, port), DashboardHandler)
        thread = threading.Thread(target=server.serve_forever, daemon=True, name="dashboard-http")
        thread.start()
        ctx.logger.info(f"Dashboard running at http://{host}:{port}")
        return server
    except OSError as exc:
        ctx.logger.warning(f"Could not start browser dashboard on {host}:{port}: {exc}")
        return None


def get_scan_schedule(current_time: dt_time) -> Tuple[Optional[str], int]:
    """Return (SmartApi candle interval, bucket_minutes) for active intraday windows."""
    if ORB_STRATEGY:
        # ORB is defined on 5-minute bars from 09:15; never fall back to 15m.
        if PEAK_MORNING_START <= current_time <= PEAK_AFTERNOON_END:
            return "FIVE_MINUTE", 5
        return None, 0
    if PEAK_MORNING_START <= current_time <= PEAK_MORNING_END:
        return "FIVE_MINUTE", 5
    if PEAK_MORNING_END < current_time < PEAK_AFTERNOON_START:
        return "FIFTEEN_MINUTE", 15
    if PEAK_AFTERNOON_START <= current_time <= PEAK_AFTERNOON_END:
        return "FIVE_MINUTE", 5
    return None, 0


def is_entry_allowed(current_time: dt_time) -> bool:
    if ORB_STRATEGY:
        return ORB_EVAL_START <= current_time <= AFTERNOON_ENTRY_CUTOFF
    return NO_ENTRY_BEFORE <= current_time <= AFTERNOON_ENTRY_CUTOFF


def compute_breakeven_stop(
    pos: Dict[str, Any],
    observed_high: float,
    observed_low: Optional[float] = None,
) -> Optional[float]:
    """Return a new protected stop once the trade reaches +1R.

    The initial risk is entry minus the original stop. Once price trades at or
    above entry + BREAKEVEN_AFTER_R x risk, the stop is moved up to the low of
    the trigger bar (or the lowest LTP seen since entry in live mode), but
    never below entry. That keeps the trade at breakeven or better without
    cutting winners that only dip to the entry price.
    """
    if BREAKEVEN_AFTER_R <= 0 or observed_high <= 0:
        return None
    if IMPROVED_STRATEGY:
        # The improved profile uses _improved_trailing_stop (breakeven + ATR
        # trail) instead of this fixed 1R breakeven rule.
        return None
    if pos.get("breakeven_armed"):
        return None
    entry = float(pos.get("entry_price") or 0.0)
    initial_sl = float(pos.get("initial_stop_loss") or pos.get("stop_loss") or 0.0)
    current_sl = float(pos.get("stop_loss") or 0.0)
    if entry <= 0 or initial_sl <= 0:
        return None
    risk = entry - initial_sl
    if risk <= 0:
        return None
    trigger = entry + BREAKEVEN_AFTER_R * risk
    if observed_high < trigger:
        return None
    if observed_low is None:
        observed_low = float(pos.get("low_since_entry") or entry)
    new_stop = round(max(entry, float(observed_low)), 2)
    if new_stop <= current_sl:
        return None
    return new_stop


def _stop_exit_reason(pos: Dict[str, Any], stop_loss: float) -> str:
    entry = float(pos.get("entry_price") or 0.0)
    if pos.get("breakeven_armed") and entry > 0 and stop_loss >= entry:
        if stop_loss > entry * 1.0005:
            return "TRAILING_STOP"
        return "BREAKEVEN_STOP"
    return "STOP_LOSS_HIT"


def _close_open_position(
    pos: Dict[str, Any],
    exit_price: float,
    exit_reason: str,
    ctx: RuntimeContext,
) -> None:
    symbol = pos["symbol"]
    order_id = ""
    if not ctx.dry_run and ctx.smart_api is not None:
        ok, resp_id = _place_mis_order(
            ctx.smart_api,
            pos.get("exchange", "NSE"),
            symbol,
            pos.get("token", ""),
            "SELL",
            int(pos["qty"]),
            ctx.logger,
        )
        if not ok:
            ctx.logger.error(f"Live square-off order failed for {symbol}: {resp_id}")
            return
        order_id = resp_id

    closed = ctx.state.close_position(
        symbol,
        exit_price=exit_price,
        exit_reason=exit_reason,
        exit_order_id=order_id,
    )
    if closed:
        log_trade_exit(ctx.logger, closed, ctx)
        
        # Record trade outcome for RL learning
        if ENABLE_RL and ctx.rl_learner:
            ctx.rl_learner.record_trade(closed['net_pnl'], ctx.current_params)
        ctx.refresh_broker_now()


def sweep_live_intraday_positions(ctx: RuntimeContext, reason: str = "EOD_SWEEP") -> int:
    """Close (in --live) or warn (in DRY_RUN) on any broker INTRADAY positions with netqty != 0."""
    if ctx.smart_api is None:
        return 0
    snap = ctx.refresh_broker_now()
    open_intraday = []
    for pos in snap.get("positions", []):
        product = str(pos.get("product") or "").upper()
        try:
            net_qty = int(float(pos.get("netqty") or 0))
        except (TypeError, ValueError):
            net_qty = 0
        if product in ("INTRADAY", "MIS") and net_qty != 0:
            open_intraday.append((pos, net_qty))

    if not open_intraday:
        return 0

    closed_count = 0
    for pos, net_qty in open_intraday:
        symbol = str(pos.get("symbol") or "")
        exch = str(pos.get("exchange") or "NSE")
        token = str(pos.get("token") or "")
        side = "SELL" if net_qty > 0 else "BUY"
        qty = abs(net_qty)
        if ctx.dry_run:
            ctx.logger.warning(
                f"[BROKER INTRADAY OPEN - DRY_RUN] {symbol} netqty={net_qty} ({reason}); "
                f"close manually or run with --live --squareoff-now to avoid broker auto-squareoff charges!"
            )
            continue

        ok, oid = _place_mis_order(ctx.smart_api, exch, symbol, token, side, qty, ctx.logger)
        if ok:
            closed_count += 1
            ctx.logger.info(
                f"[BROKER SQUAREOFF] {side} {qty} {symbol} ({exch}) | reason={reason} | order_id={oid}"
            )
        else:
            ctx.logger.error(f"[BROKER SQUAREOFF FAILED] {side} {qty} {symbol}: {oid}")

    if closed_count > 0:
        ctx.refresh_broker_now()
    return closed_count


def _monitor_open_positions(
    ctx: RuntimeContext,
    current_time: dt_time,
    force_squareoff: bool,
) -> None:
    for pos in ctx.state.open_positions_snapshot():
        symbol = pos["symbol"]
        ltp = fetch_ltp_safe(
            ctx.smart_api,
            pos.get("exchange", "NSE"),
            symbol,
            pos.get("token", ""),
            ctx.logger,
        )
        cur_price = ltp if (ltp and ltp > 0) else float(pos.get("ltp") or pos["entry_price"])
        ctx.state.update_open_ltp(symbol, cur_price)

        stop_loss = float(pos.get("stop_loss", 0.0))

        # ORB exits (priority): SL/ORL -> condition trigger (exit if profit, else wait) -> 15:10 squareoff
        if ORB_STRATEGY and pos.get("strategy") == "orb":
            if stop_loss > 0 and cur_price <= stop_loss:
                _close_open_position(pos, cur_price, "STOP_LOSS_HIT", ctx)
                continue
            if force_squareoff or current_time >= SQUAREOFF_TIME:
                reason = "MANUAL_SQUAREOFF" if force_squareoff else "EOD_SQUAREOFF"
                _close_open_position(pos, cur_price, reason, ctx)
                continue
            fetcher = getattr(ctx, "candle_fetcher", None)
            if fetcher is not None and ctx.smart_api is not None and hasattr(ctx.smart_api, "getCandleData"):
                now_ist = datetime.now(IST)
                candles = fetcher.fetch(
                    {
                        "exchange": pos.get("exchange", "NSE"),
                        "symboltoken": pos.get("token", ""),
                        "interval": "FIVE_MINUTE",
                        "fromdate": f"{now_ist.strftime('%Y-%m-%d')} 09:15",
                        "todate": now_ist.strftime("%Y-%m-%d %H:%M"),
                    },
                    cache_key=(
                        f"{pos.get('token', '')}_FIVE_MINUTE_orb",
                        now_ist.strftime("%Y-%m-%d_%H_") + str(now_ist.minute // 5),
                    ),
                    use_cache=True,
                )
                reg = filter_regular_session_candles(candles or [])
                if len(reg) >= 3:
                    closes = [float(b[4]) for b in reg]
                    rsi_now = compute_rsi(closes, period=14)
                    macd_now = compute_macd(closes, fast_period=ORB_MACD_FAST, slow_period=ORB_MACD_SLOW, signal_period=ORB_MACD_SIGNAL)
                    st_now = compute_supertrend(reg, period=ORB_SUPERTREND_PERIOD, multiplier=ORB_SUPERTREND_MULT)
                    psar_now = compute_parabolic_sar(reg, af_start=ORB_PSAR_AF_START, af_step=ORB_PSAR_AF_STEP, af_max=ORB_PSAR_AF_MAX)
                    vwap_now = compute_vwap(reg)
                    rsi_bearish = bool(rsi_now is not None and rsi_now < ORB_RSI_MIN)
                    cond_macd = bool(macd_now and float(macd_now["macd"]) > float(macd_now["signal"]))
                    cond_trend = bool((st_now and int(st_now.get("direction", 0)) == 1) or (psar_now and int(psar_now.get("direction", 0)) == 1))
                    cond_vwap = bool(vwap_now is not None and cur_price > vwap_now)
                    prior_vols = [float(b[5]) for b in reg[:-1][-10:] if float(b[5]) > 0]
                    avg_prior_vol = (sum(prior_vols) / len(prior_vols)) if prior_vols else 0.0
                    last_vol = float(reg[-1][5]) if reg else 0.0
                    vol_ratio_now = (last_vol / avg_prior_vol) if avg_prior_vol > 0 else 1.0
                    cond_vol = bool(last_vol > 0 and vol_ratio_now >= ORB_MIN_VOLUME_RATIO)
                    exit_trigger = None
                    if rsi_bearish:
                        exit_trigger = "RSI_BELOW_RANGE"
                    elif not cond_macd:
                        exit_trigger = "MACD_BEARISH"
                    elif not cond_trend:
                        exit_trigger = "TREND_REVERSAL"
                    elif not cond_vwap:
                        exit_trigger = "VWAP_BREAKDOWN"
                    elif not cond_vol:
                        exit_trigger = "VOLUME_DROP"
                    if exit_trigger:
                        entry_p = float(pos.get("entry_price", 0.0))
                        qty_p = int(pos.get("qty", 0))
                        gross_now = (cur_price - entry_p) * qty_p
                        charges_now = estimate_mis_charges(entry_p, cur_price, qty_p)
                        net_now = gross_now - charges_now
                        if net_now > 0:
                            _close_open_position(pos, cur_price, f"CONDITION_EXIT_{exit_trigger}", ctx)
                            continue
                        # net not positive (after charges) -> wait for SL / 15:10
            continue

        if force_squareoff or current_time >= SQUAREOFF_TIME:
            reason = "MANUAL_SQUAREOFF" if force_squareoff else "EOD_SQUAREOFF"
            _close_open_position(pos, cur_price, reason, ctx)
            continue

        target = float(pos.get("target_price", 0.0))
        if target > 0 and cur_price >= target:
            _close_open_position(pos, cur_price, "TARGET_HIT", ctx)
        elif stop_loss > 0 and cur_price <= stop_loss:
            _close_open_position(pos, cur_price, _stop_exit_reason(pos, stop_loss), ctx)
        else:
            if IMPROVED_STRATEGY:
                # Exit early if momentum fades / the setup is invalidated, then
                # ratchet the stop (breakeven plus ATR trail).
                fade_reason = None
                fetcher = getattr(ctx, "candle_fetcher", None)
                if fetcher is not None and hasattr(ctx, "smart_api"):
                    candles = fetcher.fetch(
                        {
                            "exchange": pos.get("exchange", "NSE"),
                            "symboltoken": pos.get("token", ""),
                            "interval": "FIVE_MINUTE",
                            "fromdate": f"{datetime.now(IST).strftime('%Y-%m-%d')} 09:15",
                            "todate": datetime.now(IST).strftime("%Y-%m-%d %H:%M"),
                        },
                        cache_key=(
                            f"{pos.get('token', '')}_FIVE_MINUTE_fade",
                            datetime.now(IST).strftime("%Y-%m-%d_%H_") 
                            + str(datetime.now(IST).minute // 5),
                        ),
                        use_cache=True,
                    )
                    if candles:
                        fade_reason = _improved_momentum_fade(
                            filter_regular_session_candles(candles), pos, cur_price
                        )
                if fade_reason:
                    _close_open_position(pos, cur_price, fade_reason, ctx)
                    continue
                observed_high = float(pos.get("high_since_entry") or cur_price)
                new_stop = _improved_trailing_stop(pos, observed_high)
            else:
                new_stop = compute_breakeven_stop(pos, cur_price)
            if new_stop is not None:
                updated = ctx.state.update_open_stop(
                    symbol, new_stop, breakeven_armed=True
                )
                if updated:
                    ctx.logger.info(
                        f"[STOP-UP] {symbol} stop moved to ₹{new_stop:.2f} "
                        f"(entry=₹{float(pos.get('entry_price', 0.0)):.2f}, "
                        f"ltp=₹{cur_price:.2f})"
                    )


def run_loop(
    host: str = DASHBOARD_HOST,
    port: int = DASHBOARD_PORT,
    exit_after_close: bool = False,
    live_mode: bool = False,
    squareoff_now: bool = False,
) -> None:
    logger, log_path = setup_daily_logger()
    state = DailyTradeState()
    ctx = RuntimeContext(state=state, logger=logger)
    ctx.dry_run = False if live_mode else DRY_RUN
    
    # Load RL state if enabled
    if ENABLE_RL and ctx.rl_learner:
        rl_state_path = LOG_DIR / "rl_state.json"
        ctx.rl_learner.load_state(rl_state_path)
        logger.info(f"RL learner initialized (ENABLE_RL={ENABLE_RL})")

    logger.info(
        f"Started mis_trade | log={log_path} | DRY_RUN={ctx.dry_run} | "
        f"budget=₹{DAILY_BUDGET_INR:.0f} ({LEVERAGE:.0f}x) | "
        f"max_trades={'UNLIMITED' if MAX_TRADES_PER_DAY <= 0 else MAX_TRADES_PER_DAY} | "
        f"squareoff={SQUAREOFF_TIME.strftime('%H:%M IST')} | "
        f"existing_trades_today={state.total_trades_today}"
    )

    smart_api, client_code = login_smartapi(logger)
    ctx.smart_api = smart_api
    ctx.client_code = client_code

    if squareoff_now:
        if state.open_positions_snapshot():
            _monitor_open_positions(ctx, datetime.now(IST).time(), force_squareoff=True)
        sweep_live_intraday_positions(ctx, reason="CLI_SQUAREOFF_NOW")
        log_session_summary(logger, state, 0, {}, label="SQUAREOFF_NOW SUMMARY")
        return

    # Base universe first, then a live activity overlay (SmartAPI turnover,
    # with the Moneycontrol list as fallback).
    base_universe = select_base_universe(smart_api=smart_api, logger=logger)
    universe = merge_activity_universe(
        base_universe, logger=logger, smart_api=smart_api
    )
    logger.info(
        f"Trading universe: {len(universe)} symbols "
        f"({sum(1 for _s, sec in universe if sec == ACTIVITY_SECTOR)} activity bypass)"
    )

    stock_tokens = load_symbol_tokens([sym for sym, _ in universe], logger=logger)
    candle_fetcher = (
        PacedCandleFetcher(
            smart_api.getCandleData,
            logger=logger,
            min_interval_sec=CANDLE_MIN_INTERVAL_SEC,
            state_path=LOG_DIR / "candle_rate_limit_state.json",
        )
        if smart_api is not None and hasattr(smart_api, "getCandleData")
        else None
    )
    ctx.candle_fetcher = candle_fetcher
    logger.info(
        f"Candle policy: >= {CANDLE_MIN_INTERVAL_SEC:.1f}s between calls, "
        f"max {CANDLE_MAX_PER_MINUTE}/min & {CANDLE_MAX_PER_HOUR}/hour | "
        f"batch_quotes={USE_BATCH_QUOTES} | max {MAX_CANDLE_CANDIDATES_PER_SCAN} candle candidates/scan"
    )

    dashboard_srv = start_dashboard_server(ctx, host=host, port=port)
    dashboard_url = f"http://{host}:{port}"
    if dashboard_srv is not None:
        logger.info(f"Browser dashboard running at {dashboard_url}")
        print(f"DASHBOARD_URL={dashboard_url}")
        # Best-effort auto-open on Android/Termux (no-op if unavailable).
        try:
            import shutil, subprocess
            opened = False
            if shutil.which("termux-open-url"):
                subprocess.Popen(["termux-open-url", dashboard_url], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                opened = True
            elif shutil.which("am"):
                subprocess.Popen(["am", "start", "-a", "android.intent.action.VIEW", "-d", dashboard_url], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                opened = True
            if opened:
                logger.info(f"Opened dashboard in browser: {dashboard_url}")
        except Exception as e:
            logger.debug(f"Could not auto-open browser: {e}")
    if dashboard_srv is not None:
        logger.info(f"Browser dashboard running at http://{host}:{port}")
        print(f"DASHBOARD_URL=http://{host}:{port}")

    # Email reporting (separate from trading execution). Simulation never sends.
    ctx.email_reporter = EmailReporter(ctx, logger=logger)
    if EMAIL_REPORTING_ENABLED:
        logger.info(
            f"Email reporting enabled | interval={EMAIL_REPORT_INTERVAL_MIN}m | "
            f"daily_summary={EMAIL_DAILY_SUMMARY_TIME} | to={EMAIL_TO or '-'} | configured={_email_reporting_configured()}"
        )

    llm_gatekeeper = LLMGatekeeper()
    ctx.refresh_broker_now()
    last_scanned_bucket: Optional[str] = None
    last_logged_phase: Optional[str] = None
    last_broker_sweep_ts: float = 0.0
    last_activity_refresh_ts: float = time.monotonic()
    start_dt = datetime.now(IST)  # Track start time for hourly refresh

    try:
        while True:
            now_ist = datetime.now(IST)
            current_time = now_ist.time()

            # Email reporting (non-blocking; never affects trading)
            if ctx.email_reporter is not None:
                ctx.email_reporter.maybe_send_periodic(now_ist)
                ctx.email_reporter.maybe_send_daily_summary(now_ist)

            # Roll over cleanly if date changes across midnight
            if now_ist.strftime("%Y-%m-%d") != state.date_str:
                log_session_summary(
                    logger,
                    state,
                    ctx.scans_completed,
                    ctx.skips_by_reason,
                    label="PREVIOUS DAY SUMMARY",
                )
                state = DailyTradeState()
                logger, log_path = setup_daily_logger()
                llm_gatekeeper.reset_if_new_day()
                with ctx.lock:
                    ctx.state = state
                    ctx.logger = logger
                    ctx.scans_completed = 0
                    ctx.skips_by_reason = {}
                    ctx.sector_changes = {}
                last_scanned_bucket = None
                logger.info(f"Rolled over to trading day {state.date_str}; log={log_path}")

            if current_time < PEAK_MORNING_START:
                phase = "PRE_MARKET"
            elif current_time <= PEAK_MORNING_END:
                phase = "PEAK_MORNING"
            elif current_time < PEAK_AFTERNOON_START:
                phase = "MIDDAY_15M"
            elif current_time <= PEAK_AFTERNOON_END:
                phase = "PEAK_AFTERNOON"
            elif current_time <= MARKET_CLOSE:
                phase = "POST_PEAK"
            else:
                phase = "MARKET_CLOSED"

            candle_interval, bucket_mins = get_scan_schedule(current_time)

            with ctx.lock:
                ctx.phase = phase
                ctx.active_interval = candle_interval or "-"
                ctx.cycle += 1
                cycle = ctx.cycle
                force_sq = ctx.squareoff_requested
                ctx.squareoff_requested = False
                ctx.llm_calls_today = llm_gatekeeper.calls_today
                ctx.llm_cooldown_sec = llm_gatekeeper.cooldown_remaining_sec()
                if candle_fetcher is not None:
                    ctx.cooldown_remaining_sec = candle_fetcher.cooldown_remaining_sec()
                    ctx.rate_limit_info = candle_fetcher.last_rate_limit_msg

            if phase != last_logged_phase:
                logger.info(
                    f"Market phase changed -> {phase} (interval={candle_interval or 'NONE'}, "
                    f"{current_time.strftime('%H:%M:%S')} IST)"
                )
                last_logged_phase = phase

            # Refresh holdings / broker positions only during market phases (saves API traffic)
            if (
                phase != "MARKET_CLOSED"
                and (time.monotonic() - ctx.last_broker_refresh_ts) >= BROKER_REFRESH_INTERVAL_SEC
            ):
                ctx.refresh_broker_now()
            
            # Refresh the base stock universe hourly
            if REFRESH_UNIVERSE_HOURLY and phase != "MARKET_CLOSED":
                hours_since_start = (now_ist - start_dt).total_seconds() / 3600
                if hours_since_start >= 1.0 and (time.monotonic() - getattr(ctx, 'last_universe_refresh_ts', 0)) >= 3600:
                    logger.info("Refreshing base stock universe (hourly update)...")
                    new_base = select_base_universe(
                        smart_api=ctx.smart_api, logger=logger, use_angel_api=True
                    )
                    if not new_base:
                        logger.warning("Universe refresh returned no symbols; keeping existing universe")
                    else:
                        base_universe = new_base
                        universe = merge_activity_universe(
                            base_universe, logger=logger, smart_api=ctx.smart_api
                        )
                        stock_tokens = load_symbol_tokens(
                            [sym for sym, _sector in universe], logger=logger
                        )
                        logger.info(
                            f"Universe updated: {len(universe)} stocks "
                            f"({sum(1 for _s, sec in universe if sec == ACTIVITY_SECTOR)} activity bypass)"
                        )
                    ctx.last_universe_refresh_ts = time.monotonic()
                    last_activity_refresh_ts = time.monotonic()

            # Refresh the live activity top-N every few minutes (not just hourly).
            if (
                USE_ACTIVITY_UNIVERSE
                and phase != "MARKET_CLOSED"
                and base_universe
                and (time.monotonic() - last_activity_refresh_ts) >= LIVE_ACTIVITY_REFRESH_SEC
            ):
                logger.info("Refreshing live activity universe...")
                new_universe = merge_activity_universe(
                    base_universe, logger=logger, smart_api=ctx.smart_api
                )
                has_new_activity = any(sec == ACTIVITY_SECTOR for _s, sec in new_universe)
                has_old_activity = any(sec == ACTIVITY_SECTOR for _s, sec in universe)
                if new_universe and (has_new_activity or not has_old_activity):
                    if new_universe != universe:
                        universe = new_universe
                        stock_tokens = load_symbol_tokens(
                            [sym for sym, _sector in universe], logger=logger
                        )
                        logger.info(
                            f"Activity universe updated: {len(universe)} stocks "
                            f"({sum(1 for _s, sec in universe if sec == ACTIVITY_SECTOR)} activity bypass)"
                        )
                    else:
                        logger.info("Activity universe unchanged after refresh")
                else:
                    logger.warning("Activity refresh empty; keeping existing universe")
                last_activity_refresh_ts = time.monotonic()

            # Monitor active script MIS positions (Target / SL / Square-off)
            if state.open_positions_snapshot():
                _monitor_open_positions(ctx, current_time, force_squareoff=force_sq)

            # Sweep any remaining broker INTRADAY positions at 15:05 IST or manual squareoff
            if force_sq or (SQUAREOFF_TIME <= current_time <= MARKET_CLOSE):
                if force_sq or (time.monotonic() - last_broker_sweep_ts) >= 15.0:
                    last_broker_sweep_ts = time.monotonic()
                    sweep_live_intraday_positions(
                        ctx,
                        reason="MANUAL_SQUAREOFF" if force_sq else "EOD_AUTO_PROTECT",
                    )

            if phase == "MARKET_CLOSED":
                if exit_after_close or not KEEP_DASHBOARD_AFTER_CLOSE:
                    log_session_summary(
                        logger,
                        state,
                        ctx.scans_completed,
                        ctx.skips_by_reason,
                        label="MARKET CLOSE SUMMARY",
                    )
                    break
                time.sleep(POLL_INTERVAL_SEC)
                continue

            # Fetch 5m data in peak hours (09:15-11:15, 13:15-15:15) and 15m data in midday (11:15-13:15)
            can_enter_trades = is_entry_allowed(current_time)
            bucket = (
                f"{now_ist.strftime('%Y-%m-%d_%H')}_{now_ist.minute // bucket_mins}_{candle_interval}"
                if candle_interval and bucket_mins > 0
                else ""
            )
            should_scan = (
                candle_interval is not None
                and candle_fetcher is not None
                and bucket != last_scanned_bucket
                and not candle_fetcher.is_in_cooldown()
                and now_ist.second >= 5
            )

            if cycle % 12 == 1:
                stats = state.summary_stats()
                candle_stats = (
                    f" | candle_reqs={candle_fetcher.total_requests} "
                    f"cache_hits={candle_fetcher.total_cache_hits} "
                    f"rate_limits={candle_fetcher.total_rate_limits}"
                    if candle_fetcher is not None
                    else ""
                )
                logger.info(
                    f"Cycle {cycle} | IST={current_time.strftime('%H:%M:%S')} | phase={phase} | "
                    f"interval={candle_interval or 'NONE'} | trades={stats['closed_count']} closed/{stats['open_count']} open | "
                    f"net=₹{stats['net_pnl']:.2f} | unrealized=₹{stats['unrealized_pnl']:.2f}"
                    f"{candle_stats}"
                )

            if should_scan and candle_fetcher is not None and candle_interval is not None:
                last_scanned_bucket = bucket
                with ctx.lock:
                    ctx.scans_completed += 1
                
                # Select parameters using RL if enabled
                if ENABLE_RL and ctx.rl_learner:
                    selected_params = ctx.rl_learner.select_parameters()
                    ctx.current_params = selected_params
                    logger.info(f"RL: Selected parameters - RSI:{selected_params['MIN_RSI']}-{selected_params['MAX_RSI']} Vol:{selected_params['MIN_VOLUME_RATIO']} Gap:{selected_params['MAX_GAP_PCT']} Wick:{selected_params['MAX_TOP_WICK_RATIO']}")
                    
                    # Temporarily update global parameters for this scan
                    global MIN_RSI, MAX_RSI, MIN_VOLUME_RATIO, MAX_GAP_PCT, MAX_TOP_WICK_RATIO
                    MIN_RSI, MAX_RSI = selected_params['MIN_RSI'], selected_params['MAX_RSI']
                    MIN_VOLUME_RATIO = selected_params['MIN_VOLUME_RATIO']
                    MAX_GAP_PCT = selected_params['MAX_GAP_PCT']
                    MAX_TOP_WICK_RATIO = selected_params['MAX_TOP_WICK_RATIO']
                    ctx.last_scan_time = now_ist.strftime("%H:%M:%S")

                # 1. Fetch sector index moves and stock quotes in one batched call.
                #    getMarketData allows 50 tokens/request; historical candles only
                #    allow ~40/min, so pre-screening here avoids most candle calls.
                active_sectors = set(STOCK_SECTOR_MAP.values())
                sector_pcts: Dict[str, float] = {}
                quotes: Dict[str, Dict[str, Any]] = {}

                index_tokens = [
                    idx_token
                    for idx_name, (_exch, idx_token) in INDEX_TOKEN_MAP.items()
                    if idx_name in active_sectors
                ]
                stock_token_list = [token for _exch, token in stock_tokens.values()]
                if (
                    USE_BATCH_QUOTES
                    and smart_api is not None
                    and hasattr(smart_api, "getMarketData")
                    and not candle_fetcher.is_in_cooldown()
                ):
                    quotes = fetch_market_quotes(
                        smart_api,
                        {"NSE": index_tokens + stock_token_list},
                        logger,
                    )
                    sector_pcts = compute_sector_pcts_from_quotes(quotes, active_sectors)

                # Fallback: derive index moves from candles only if quote API failed.
                if not sector_pcts:
                    for idx_name, (exch, idx_token) in INDEX_TOKEN_MAP.items():
                        if idx_name not in active_sectors:
                            continue
                        if candle_fetcher.is_in_cooldown():
                            break
                        candles = candle_fetcher.fetch(
                            {
                                "exchange": exch,
                                "symboltoken": idx_token,
                                "interval": candle_interval,
                                "fromdate": f"{now_ist.strftime('%Y-%m-%d')} 09:15",
                                "todate": now_ist.strftime("%Y-%m-%d %H:%M"),
                            },
                            cache_key=(f"IDX_{idx_token}_{candle_interval}", bucket),
                            use_cache=True,
                        )
                        reg_idx = filter_regular_session_candles(candles) if candles else []
                        if reg_idx:
                            # Use open -> latest close for intraday strength; daily
                            # candle close is the previous session, not today's.
                            idx_open = float(reg_idx[0][1])
                            idx_close = float(reg_idx[-1][4])
                            sector_pcts[idx_name] = round(_compute_pct_change(idx_open, idx_close), 2)

                with ctx.lock:
                    ctx.sector_changes = sector_pcts

                if not sector_pcts:
                    with ctx.lock:
                        ctx.skips_by_reason["index_candles_unavailable"] = (
                            ctx.skips_by_reason.get("index_candles_unavailable", 0) + 1
                        )
                elif can_enter_trades and _improved_entries_allowed(state)[0]:
                    # 2. Pre-screen with quote data, then spend candle quota only on
                    #    the most promising symbols instead of the whole universe.
                    deferred_syms = {_normalise_symbol(s) for s in _candle_deferred}
                    _candle_deferred.clear()
                    selected, pre_skips = rank_candle_candidates(
                        universe=universe,
                        stock_tokens=stock_tokens,
                        quotes=quotes,
                        sector_pcts=sector_pcts,
                        state=state,
                        max_candidates=MAX_CANDLE_CANDIDATES_PER_SCAN,
                        priority_symbols=deferred_syms,
                    )
                    with ctx.lock:
                        for reason, count in pre_skips.items():
                            ctx.skips_by_reason[reason] = ctx.skips_by_reason.get(reason, 0) + count
                    logger.info(
                        f"Scan {bucket}: quotes={len(quotes)} sectors={len(sector_pcts)} "
                        f"candle_candidates={len(selected)}/{len(universe)} "
                        f"api_calls={candle_fetcher.total_requests} "
                        f"cache_hits={candle_fetcher.total_cache_hits} "
                        f"deferred={len(_candle_deferred)}"
                    )

                    candidates: List[Dict[str, Any]] = []
                    for idx, item in enumerate(selected):
                        if candle_fetcher.is_in_cooldown() and not _wait_out_short_cooldown(candle_fetcher):
                            deferred_n = _defer_candle_symbols(selected[idx:])
                            names = [str(i.get("symbol")) for i in selected[idx:]]
                            logger.warning(
                                f"Candle cooldown active "
                                f"({candle_fetcher.cooldown_remaining_sec():.0f}s left); "
                                f"deferred {deferred_n} candidates to the next bucket "
                                f"instead of aborting the scan: {', '.join(names[:20])}"
                            )
                            break
                        candidate, reason = evaluate_stock_candidate(
                            symbol=item["symbol"],
                            sector=item["sector"],
                            exch=item["exchange"],
                            token=item["token"],
                            sector_pct=sector_pcts.get(item["sector"], 0.0),
                            now_ist=now_ist,
                            bucket=bucket,
                            candle_interval=candle_interval,
                            candle_fetcher=candle_fetcher,
                            smart_api=smart_api,
                            state=state,
                            logger=logger,
                            dry_run=ctx.dry_run,
                            quote=item["quote"],
                            ignore_sector_filter=bool(item.get("is_momentum")),
                            nifty_pct=sector_pcts.get("NIFTY 50"),
                        )
                        if candidate is None:
                            with ctx.lock:
                                ctx.skips_by_reason[reason] = ctx.skips_by_reason.get(reason, 0) + 1
                            ctx.record_scan_event({
                                "time": datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S IST"),
                                "symbol": item.get("symbol"),
                                "status": "REJECTED",
                                "reason": reason,
                                "bucket": bucket,
                            })
                            logger.info(
                                f"Entry rejected {item.get('symbol')}: {reason}"
                            )
                            if (
                                reason == "stock_candles_unavailable"
                                and candle_fetcher.is_in_cooldown()
                            ):
                                deferred_n = _defer_candle_symbols(selected[idx:])
                                names = [str(i.get("symbol")) for i in selected[idx:]]
                                logger.warning(
                                    f"Candle throttle while fetching {item.get('symbol')}; "
                                    f"deferred {deferred_n} candidates to the next bucket: "
                                    f"{', '.join(names[:20])}"
                                )
                                break
                            continue
                        candidates.append(candidate)
                        ctx.record_scan_event({
                            "time": datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S IST"),
                            "symbol": item.get("symbol"),
                            "status": "PICKED",
                            "reason": "passed_entry_checks",
                            "bucket": bucket,
                        })

                    if candidates:
                        candidates.sort(
                            key=lambda c: (
                                bool(c.get("is_momentum")),
                                float(c.get("sector_pct", 0.0)),
                                float(c.get("target_price", 0.0)) - float(c.get("entry_price", 0.0)),
                            ),
                            reverse=True,
                        )
                        
                        # Enter top N candidates (multiple trades per scan)
                        trades_this_scan = 0
                        for candidate in candidates[:MAX_TRADES_PER_SCAN]:
                            if trades_this_scan >= MAX_TRADES_PER_SCAN:
                                break
                            
                            # Check if already in open positions
                            if candidate["symbol"] in state.open_positions_snapshot():
                                continue
                            
                            # Check max concurrent positions
                            max_concurrent_now = (
                                IMPROVED_MAX_CONCURRENT
                                if IMPROVED_STRATEGY
                                else MAX_CONCURRENT_POSITIONS
                            )
                            if len(state.open_positions_snapshot()) >= max_concurrent_now:
                                break
                            if (
                                IMPROVED_STRATEGY
                                and IMPROVED_MAX_TRADES_PER_DAY > 0
                                and state.total_trades_today >= IMPROVED_MAX_TRADES_PER_DAY
                            ):
                                break
                            
                            chosen = candidate
                            order_id = ""
                            place_ok = True
                            if not ctx.dry_run and smart_api is not None:
                                place_ok, oid = _place_mis_order(
                                    smart_api,
                                    chosen["exchange"],
                                    chosen["symbol"],
                                    chosen["token"],
                                    "BUY",
                                    int(chosen["qty"]),
                                    logger,
                                )
                                if not place_ok:
                                    with ctx.lock:
                                        ctx.skips_by_reason["order_rejected"] = (
                                            ctx.skips_by_reason.get("order_rejected", 0) + 1
                                        )
                                    logger.warning(f"Order rejected for {chosen['symbol']}")
                                    ctx.record_scan_event({
                                        "time": datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S IST"),
                                        "symbol": chosen.get("symbol"),
                                        "status": "ORDER_REJECTED",
                                        "reason": "broker_order_rejected",
                                        "bucket": bucket,
                                    })
                                    continue
                                else:
                                    order_id = oid

                            trade = state.set_open_position(
                                symbol=chosen["symbol"],
                                qty=int(chosen["qty"]),
                                entry_price=float(chosen["entry_price"]),
                                token=chosen["token"],
                                exchange=chosen["exchange"],
                                sector=chosen["sector"],
                                target_price=float(chosen["target_price"]),
                                stop_loss=float(chosen["stop_loss"]),
                                entry_reason=f"{chosen['reason']}",
                                order_id=order_id,
                                dry_run=ctx.dry_run,
                                metrics=chosen,
                            )
                            log_trade_entry(logger, trade, ctx)
                            ctx.refresh_broker_now()
                            trades_this_scan += 1
                            logger.info(f"Entered {chosen['symbol']} (trade {trades_this_scan}/{MAX_TRADES_PER_SCAN} this scan)")
                        
                        if trades_this_scan > 0:
                            logger.info(f"Completed scan with {trades_this_scan} trade(s)")

                elif can_enter_trades:
                    # Improved profile blocked this scan (daily loss cap, three
                    # losses in a row, trade limit, or max concurrent positions).
                    _ok, block_reason = _improved_entries_allowed(state)
                    with ctx.lock:
                        ctx.skips_by_reason[block_reason] = (
                            ctx.skips_by_reason.get(block_reason, 0) + 1
                        )

            time.sleep(POLL_INTERVAL_SEC)

    except KeyboardInterrupt:
        logger.info("Interrupted by user (Ctrl+C); writing session summary.")
    finally:
        # Save RL state if enabled
        if ENABLE_RL and ctx.rl_learner:
            rl_state_path = LOG_DIR / "rl_state.json"
            ctx.rl_learner.save_state(rl_state_path)
            logger.info("RL state saved for next session")
        
        if dashboard_srv is not None:
            dashboard_srv.shutdown()
        log_session_summary(
            logger,
            state,
            ctx.scans_completed,
            ctx.skips_by_reason,
            label="EXIT SUMMARY",
        )


def _parse_candle_dt(raw_ts: Any) -> datetime:
    dt = datetime.fromisoformat(str(raw_ts))
    return dt if dt.tzinfo is not None else dt.replace(tzinfo=IST)


def resample_five_to_ten(
    candles_5m: List[Any],
    anchor: dt_time = ORB_WINDOW_START,
    target_minutes: int = 10,
) -> List[List[Any]]:
    """Build 10-minute candles from cached 5-minute bars, with no API requests.

    Bars are aligned to the session anchor (09:15 IST) and a target candle is
    emitted only when every 5-minute half is present, so an incomplete final
    pair is never used. Returns ``[iso_start, open, high, low, close, volume]``.
    """
    if not candles_5m or target_minutes <= 5:
        return []
    try:
        first_dt = _parse_candle_dt(candles_5m[0][0])
    except Exception:
        return []
    anchor_dt = datetime.combine(first_dt.date(), anchor, tzinfo=IST)
    halves_needed = set(range(0, target_minutes, 5))

    buckets: Dict[datetime, Dict[int, Any]] = {}
    for bar in candles_5m:
        try:
            dt = _parse_candle_dt(bar[0])
            float(bar[1]), float(bar[2]), float(bar[3]), float(bar[4]), float(bar[5])
        except Exception:
            continue
        if dt.date() != first_dt.date() or dt < anchor_dt:
            continue
        offset = int((dt - anchor_dt).total_seconds() // 60)
        bucket_start = anchor_dt + timedelta(
            minutes=(offset // target_minutes) * target_minutes
        )
        buckets.setdefault(bucket_start, {})[offset % target_minutes] = bar

    out: List[List[Any]] = []
    for start in sorted(buckets):
        halves = buckets[start]
        if not halves_needed.issubset(halves):
            continue
        ordered = [halves[offset] for offset in sorted(halves_needed)]
        out.append(
            [
                start.isoformat(),
                float(ordered[0][1]),
                max(float(b[2]) for b in ordered),
                min(float(b[3]) for b in ordered),
                float(ordered[-1][4]),
                sum(float(b[5]) for b in ordered),
            ]
        )
    return out


def orb_signal_crosses_range(signal_bar: Any, orh: float) -> bool:
    """True when the signal bar actually crosses ORH (started at/below it)."""
    try:
        s_low = float(signal_bar[3])
        s_high = float(signal_bar[2])
    except Exception:
        return False
    return bool(s_low <= orh < s_high)


def orb_entry_within_extension(fill_price: float, orh: float, max_pct: float) -> bool:
    """True when the fill is not chasing too far above ORH (0 disables the cap)."""
    if max_pct <= 0 or orh <= 0:
        return True
    max_entry = orh * (1.0 + max_pct / 100.0)
    return bool(fill_price <= max_entry + 1e-9)


def aggregate_15m_candles(candles_5m: List[Any]) -> List[List[Any]]:
    """Aggregate 5-minute OHLCV candles into 15-minute bars."""
    buckets: Dict[datetime, List[Any]] = {}
    for bar in candles_5m:
        dt = _parse_candle_dt(bar[0])
        b_dt = dt.replace(minute=(dt.minute // 15) * 15, second=0, microsecond=0)
        o, h, l, c, v = float(bar[1]), float(bar[2]), float(bar[3]), float(bar[4]), float(bar[5])
        if b_dt not in buckets:
            buckets[b_dt] = [b_dt.isoformat(), o, h, l, c, v]
        else:
            cur = buckets[b_dt]
            cur[2] = max(cur[2], h)
            cur[3] = min(cur[3], l)
            cur[4] = c
            cur[5] += v
    return [buckets[k] for k in sorted(buckets.keys())]


def run_simulation(
    sim_date_arg: str,
    host: str = DASHBOARD_HOST,
    port: int = DASHBOARD_PORT,
    serve_dashboard: bool = False,
    slippage_pct: Optional[float] = None,
) -> None:
    """Replay today's (or YYYY-MM-DD's) real Angel One candles to evaluate strategy P&L."""
    slip_pct = SIM_SLIPPAGE_PCT if slippage_pct is None else max(0.0, slippage_pct)

    def slip_down(price: float) -> float:
        return round(price * (1.0 - slip_pct / 100.0), 2) if slip_pct else price

    sim_date = (
        datetime.now(IST).strftime("%Y-%m-%d")
        if sim_date_arg.upper() == "TODAY"
        else sim_date_arg.strip()
    )
    sim_day = datetime.strptime(sim_date, "%Y-%m-%d").replace(tzinfo=IST)
    today_str = datetime.now(IST).strftime("%Y-%m-%d")

    logger, log_path = setup_daily_logger("mis_sim")
    state = DailyTradeState(
        date_str=sim_date,
        state_filename=f"sim_report_{sim_date}.json",
        write_journal=False,
        load_existing=False,
    )
    smart_api, client_code = login_smartapi(logger)
    if smart_api is None or not hasattr(smart_api, "getCandleData"):
        logger.error("Cannot simulate: SmartApi login/SDK unavailable.")
        return
    include_activity = (sim_date == today_str) or SIM_INCLUDE_ACTIVITY
    use_live_universe_for_past = (
        sim_date != today_str
        and (SIM_INCLUDE_ACTIVITY or UNIVERSE_ALLOW_LIVE_QUOTES_FOR_PAST)
    )
    if sim_date != today_str and not use_live_universe_for_past:
        # Past-date replay: build the candidate universe from prior-session bars
        # only. Do not use today's quotes to pick yesterday's stocks.
        universe = select_historical_universe(sim_date, logger)
        if universe:
            logger.info(
                f"Backtest universe: {len(universe)} symbols from cached pre-session "
                "data (no look-ahead from the simulation date)"
            )
        else:
            logger.warning(
                f"Backtest note: {sim_date} has no cached pre-session universe. "
                "Using the static STOCK_SECTOR_MAP; live quotes are NOT used for "
                "past-date selection (set UNIVERSE_ALLOW_LIVE_QUOTES_FOR_PAST=true "
                "to opt into the old, look-ahead-prone behavior)."
            )
            universe = [(sym, sector) for sym, sector in STOCK_SECTOR_MAP.items()]
    else:
        if use_live_universe_for_past:
            logger.warning(
                f"Backtest note: {sim_date} is not today and live-universe mode is "
                "enabled. The current quote/activity feed is NOT historical and can "
                "introduce selection bias."
            )
        universe = select_universe(
            smart_api=smart_api,
            logger=logger,
            include_activity=include_activity,
        )

    stock_tokens = load_symbol_tokens([sym for sym, _ in universe], logger=logger)
    candle_fetcher = PacedCandleFetcher(
        smart_api.getCandleData,
        logger=logger,
        min_interval_sec=CANDLE_MIN_INTERVAL_SEC,
        state_path=LOG_DIR / "candle_rate_limit_state_sim.json",
    )
    # Simulation context: never send emails/reports.
    ctx = RuntimeContext(state=state, logger=logger)
    ctx.dry_run = True
    ctx.mode = "SIMULATION"
    ctx.phase = "SIMULATION"
    ctx.client_code = client_code or "SIM"
    ctx.smart_api = smart_api
    ctx.candle_fetcher = candle_fetcher
    ctx.email_reporter = None

    from_intraday = f"{sim_date} 09:15"
    to_intraday = f"{sim_date} 15:25"
    from_daily = (sim_day - timedelta(days=7)).strftime("%Y-%m-%d 09:15")
    to_daily = (sim_day - timedelta(days=1)).strftime("%Y-%m-%d 15:30")

    logger.info(f"Starting simulation for {sim_date} (client={client_code}) | log={log_path}")

    # For today's session the batch quote's `close` field is exactly the previous
    # day's close, so one quote call can replace 30 ONE_DAY candle requests.
    sim_quotes: Dict[str, Dict[str, Any]] = {}
    if (
        USE_BATCH_QUOTES
        and sim_date == today_str
        and smart_api is not None
        and hasattr(smart_api, "getMarketData")
    ):
        sim_index_tokens = [
            idx_token
            for idx_name, (_exch, idx_token) in INDEX_TOKEN_MAP.items()
            if idx_name in set(STOCK_SECTOR_MAP.values())
        ]
        sim_stock_tokens = [token for _exch, token in stock_tokens.values()]
        sim_quotes = fetch_market_quotes(
            smart_api,
            {"NSE": sim_index_tokens + sim_stock_tokens},
            logger,
        )
        logger.info(
            f"Mock drill: fetched {len(sim_quotes)} batch quotes; "
            "previous close will reuse quote.close where available."
        )

    active_sectors = set(STOCK_SECTOR_MAP.values())
    # 1. Download all 5m index candles once (wait out rate-limit cooldown so no symbols drop)
    idx_5m: Dict[str, List[Any]] = {}
    timeline_set = set()
    for idx_name, (exch, idx_token) in INDEX_TOKEN_MAP.items():
        if idx_name not in active_sectors:
            continue
        bars = candle_fetcher.fetch(
            {
                "exchange": exch,
                "symboltoken": idx_token,
                "interval": "FIVE_MINUTE",
                "fromdate": from_intraday,
                "todate": to_intraday,
            },
            wait_on_cooldown=True,
        )
        if bars:
            reg_bars = filter_regular_session_candles(bars)
            idx_5m[idx_name] = reg_bars
            for b in reg_bars:
                timeline_set.add(_parse_candle_dt(b[0]))

    if not timeline_set:
        logger.warning(f"No 5-minute index candles returned for {sim_date} (holiday/weekend or rate limit).")
        return

    # 2. Download stock 1D (prev close) + 5m candles once per symbol
    stock_5m: Dict[str, List[Any]] = {}
    stock_15m: Dict[str, List[Any]] = {}
    stock_prev_close: Dict[str, Optional[float]] = {}
    prev_close_from_quotes = 0
    for loaded, (symbol, _sector) in enumerate(universe, start=1):
        exch_tok = stock_tokens.get(symbol)
        if not exch_tok:
            continue
        exch, token = exch_tok

        prev_close = _quote_float(sim_quotes.get(str(token)), "close")
        if prev_close is not None:
            prev_close_from_quotes += 1
        else:
            d_bars = candle_fetcher.fetch(
                {
                    "exchange": exch,
                    "symboltoken": token,
                    "interval": "ONE_DAY",
                    "fromdate": from_daily,
                    "todate": to_daily,
                },
                wait_on_cooldown=True,
            )
            prev_close = float(d_bars[-1][4]) if d_bars else None
        stock_prev_close[symbol] = prev_close

        s_bars = candle_fetcher.fetch(
            {
                "exchange": exch,
                "symboltoken": token,
                "interval": "FIVE_MINUTE",
                "fromdate": from_intraday,
                "todate": to_intraday,
            },
            wait_on_cooldown=True,
        )
        if s_bars:
            reg_s_bars = filter_regular_session_candles(s_bars)
            stock_5m[symbol] = reg_s_bars
            stock_15m[symbol] = aggregate_15m_candles(reg_s_bars)
            for b in reg_s_bars:
                timeline_set.add(_parse_candle_dt(b[0]))

        if loaded % 5 == 0 or loaded == len(universe):
            logger.info(
                f"Mock drill data: {loaded}/{len(universe)} symbols processed "
                f"({len(stock_5m)} with candles, prev_close_from_quotes={prev_close_from_quotes}, "
                f"candle_reqs={candle_fetcher.total_requests})"
            )

    timeline = sorted(timeline_set)
    logger.info(
        f"Loaded {len(idx_5m)} indices & {len(stock_5m)}/{len(universe)} stocks across {len(timeline)} bars "
        f"(prev_close_from_quotes={prev_close_from_quotes}, candle_reqs={candle_fetcher.total_requests})."
    )

    # Index lookup by timestamp for O(1) bar inspection
    stock_5m_by_ts: Dict[str, Dict[datetime, Any]] = {
        sym: {_parse_candle_dt(b[0]): b for b in bars}
        for sym, bars in stock_5m.items()
    }

    # Previous-session index closes, used as the base for intraday sector
    # strength so an opening gap is measured correctly. Batch quotes include
    # the index tokens for today's simulation; otherwise fall back to open.
    idx_prev_close: Dict[str, Optional[float]] = {}
    for idx_name, (_exch, idx_token) in INDEX_TOKEN_MAP.items():
        if idx_name not in active_sectors:
            continue
        idx_prev_close[idx_name] = _quote_float(sim_quotes.get(str(idx_token)), "close")

    skips_by_reason: Dict[str, int] = {}
    scans_completed = 0
    llm_gatekeeper = LLMGatekeeper()
    last_sector_changes: Dict[str, float] = {}

    # 3. Walk chronologically through each 5-minute bar
    for bar_dt in timeline:
        bar_time = bar_dt.time()

        # Monitor open simulated positions using current 5m bar high/low/close
        for pos in state.open_positions_snapshot():
            sym = pos["symbol"]
            bar = stock_5m_by_ts.get(sym, {}).get(bar_dt)
            if bar is None:
                continue
            b_open, b_high, b_low, b_close = float(bar[1]), float(bar[2]), float(bar[3]), float(bar[4])
            state.update_open_ltp(sym, b_close, high=b_high)

            stop_loss = float(pos.get("stop_loss", 0.0))

            # ORB exits:
            # 1) SL/ORL hit (priority)
            # 2) any entry condition flips bearish ("trigger") -> exit at bar close if in profit; if negative wait for SL/EOD
            # 3) time squareoff 15:10
            if ORB_STRATEGY and pos.get("strategy") == "orb":
                if stop_loss > 0 and b_low <= stop_loss:
                    closed = state.close_position(
                        sym,
                        exit_price=slip_down(stop_loss),
                        exit_reason="STOP_LOSS_HIT",
                        now_ts=bar_dt,
                    )
                    if closed:
                        log_trade_exit(logger, closed)
                    continue

                sym_bars = [
                    b
                    for dt, b in sorted(stock_5m_by_ts.get(sym, {}).items())
                    if dt <= bar_dt
                ]
                reg = filter_regular_session_candles(sym_bars)
                exit_trigger = None
                if len(reg) >= 3:
                    closes = [float(b[4]) for b in reg]
                    rsi_now = compute_rsi(closes, period=14)
                    macd_now = compute_macd(closes, fast_period=ORB_MACD_FAST, slow_period=ORB_MACD_SLOW, signal_period=ORB_MACD_SIGNAL)
                    st_now = compute_supertrend(reg, period=ORB_SUPERTREND_PERIOD, multiplier=ORB_SUPERTREND_MULT)
                    psar_now = compute_parabolic_sar(reg, af_start=ORB_PSAR_AF_START, af_step=ORB_PSAR_AF_STEP, af_max=ORB_PSAR_AF_MAX)
                    vwap_now = compute_vwap(reg)
                    rsi_bearish = bool(rsi_now is not None and rsi_now < ORB_RSI_MIN)
                    cond_macd = bool(macd_now and float(macd_now["macd"]) > float(macd_now["signal"]))
                    cond_trend = bool((st_now and int(st_now.get("direction", 0)) == 1) or (psar_now and int(psar_now.get("direction", 0)) == 1))
                    cond_vwap = bool(vwap_now is not None and b_close > vwap_now)
                    prior_vols = [float(b[5]) for b in reg[:-1][-10:] if float(b[5]) > 0]
                    avg_prior_vol = (sum(prior_vols) / len(prior_vols)) if prior_vols else 0.0
                    vol_ratio_now = (float(reg[-1][5]) / avg_prior_vol) if avg_prior_vol > 0 else 1.0
                    cond_vol = bool(float(reg[-1][5]) > 0 and vol_ratio_now >= ORB_MIN_VOLUME_RATIO)
                    # trigger when any condition is no longer bullish
                    if rsi_bearish:
                        exit_trigger = "RSI_BELOW_RANGE"
                    elif not cond_macd:
                        exit_trigger = "MACD_BEARISH"
                    elif not cond_trend:
                        exit_trigger = "TREND_REVERSAL"
                    elif not cond_vwap:
                        exit_trigger = "VWAP_BREAKDOWN"
                    elif not cond_vol:
                        exit_trigger = "VOLUME_DROP"

                if exit_trigger:
                    entry_p = float(pos.get("entry_price", 0.0))
                    qty_p = int(pos.get("qty", 0))
                    exit_px = slip_down(b_close)
                    gross_now = (exit_px - entry_p) * qty_p
                    charges_now = estimate_mis_charges(entry_p, exit_px, qty_p)
                    net_now = gross_now - charges_now
                    if net_now > 0:
                        closed = state.close_position(
                            sym,
                            exit_price=exit_px,
                            exit_reason=f"CONDITION_EXIT_{exit_trigger}",
                            now_ts=bar_dt,
                        )
                        if closed:
                            log_trade_exit(logger, closed)
                        continue
                    # net not positive (after charges) -> wait for SL or market close

                if bar_time >= SQUAREOFF_TIME:
                    closed = state.close_position(
                        sym,
                        exit_price=slip_down(b_open) if bar_dt.time() == SQUAREOFF_TIME else slip_down(b_close),
                        exit_reason="EOD_SQUAREOFF",
                        now_ts=bar_dt,
                    )
                    if closed:
                        log_trade_exit(logger, closed)
                continue

            if bar_time >= SQUAREOFF_TIME:
                closed = state.close_position(
                    sym,
                    exit_price=slip_down(b_open),
                    exit_reason="EOD_SQUAREOFF",
                    now_ts=bar_dt,
                )
                if closed:
                    log_trade_exit(logger, closed)
                continue

            target = float(pos.get("target_price", 0.0))
            # Conservative check: stop-loss checked before target if both occur in same bar
            if stop_loss > 0 and b_low <= stop_loss:
                closed = state.close_position(
                    sym,
                    exit_price=slip_down(stop_loss),
                    exit_reason=_stop_exit_reason(pos, stop_loss),
                    now_ts=bar_dt,
                )
                if closed:
                    log_trade_exit(logger, closed)
            elif target > 0 and b_high >= target:
                closed = state.close_position(
                    sym,
                    exit_price=slip_down(target),
                    exit_reason="TARGET_HIT",
                    now_ts=bar_dt,
                )
                if closed:
                    log_trade_exit(logger, closed)
            else:
                if IMPROVED_STRATEGY:
                    # Momentum-fade / invalidation exit at the bar close.
                    sym_bars = [
                        b
                        for dt, b in sorted(stock_5m_by_ts.get(sym, {}).items())
                        if dt <= bar_dt
                    ]
                    fade_reason = _improved_momentum_fade(sym_bars, pos, b_close)
                    if fade_reason:
                        closed = state.close_position(
                            sym,
                            exit_price=slip_down(b_close),
                            exit_reason=fade_reason,
                            now_ts=bar_dt,
                        )
                        if closed:
                            log_trade_exit(logger, closed)
                        continue
                    new_stop = _improved_trailing_stop(pos, b_high)
                    stop_label = "[STOP-UP]"
                else:
                    # Arm the breakeven stop after the bar closes; exits are checked
                    # from the next bar onward to avoid a same-bar high/low artefact.
                    new_stop = compute_breakeven_stop(pos, b_high, observed_low=b_low)
                    stop_label = "[BREAKEVEN]"
                if new_stop is not None:
                    updated = state.update_open_stop(
                        sym, new_stop, breakeven_armed=True
                    )
                    if updated:
                        logger.info(
                            f"{stop_label} {sym} stop moved to ₹{new_stop:.2f} "
                            f"(entry=₹{float(pos.get('entry_price', 0.0)):.2f}, "
                            f"bar_high=₹{b_high:.2f})"
                        )

        candle_interval, bucket_mins = get_scan_schedule(bar_time)
        if ORB_STRATEGY:
            # ORB evaluates on 5-min bar closes at/after 09:35.
            if bar_time < ORB_EVAL_START or bar_time > AFTERNOON_ENTRY_CUTOFF:
                continue
            if (bar_dt.minute % 5) != 0:
                continue
            candle_interval = "FIVE_MINUTE"
        else:
            if candle_interval is None or not is_entry_allowed(bar_time):
                continue
            if bucket_mins == 15 and (bar_dt.minute % 15 != 0):
                continue

        scans_completed += 1
        sector_pcts: Dict[str, float] = {}
        for idx_name, bars in idx_5m.items():
            visible = [b for b in bars if _parse_candle_dt(b[0]) < bar_dt]
            if visible:
                idx_open = float(visible[0][1])
                idx_close = float(visible[-1][4])
                base = idx_prev_close.get(idx_name)
                if base is None or base <= 0:
                    base = idx_open
                sector_pcts[idx_name] = round(_compute_pct_change(base, idx_close), 2)
        last_sector_changes = sector_pcts

        improved_ok, improved_block_reason = _improved_entries_allowed(state)
        if not improved_ok and not ORB_STRATEGY:
            skips_by_reason[improved_block_reason] = (
                skips_by_reason.get(improved_block_reason, 0) + 1
            )
            continue
        if ORB_STRATEGY:
            # ORB daily loss cap (realized)
            loss = orb_daily_realized_loss(state)
            if ORB_DAILY_LOSS_CAP_INR > 0 and loss <= -abs(ORB_DAILY_LOSS_CAP_INR):
                skips_by_reason["daily_loss_cap_reached"] = skips_by_reason.get("daily_loss_cap_reached", 0) + 1
                continue

        candidates: List[Dict[str, Any]] = []
        for symbol, sector in universe:
            if ORB_STRATEGY:
                allowed, gate_reason = orb_entries_allowed(state, symbol)
                if not allowed:
                    skips_by_reason[gate_reason] = skips_by_reason.get(gate_reason, 0) + 1
                    continue
            else:
                max_entries_sym = _max_entries_for_symbol()
                if max_entries_sym > 0 and _symbol_entries_today(state, symbol) >= max_entries_sym:
                    skips_by_reason["max_symbol_entries_day"] = skips_by_reason.get("max_symbol_entries_day", 0) + 1
                    continue
                if IMPROVED_STRATEGY:
                    allowed, gate_reason = state.can_open_symbol(
                        symbol,
                        max_trades_per_day=IMPROVED_MAX_TRADES_PER_DAY,
                        max_concurrent=IMPROVED_MAX_CONCURRENT,
                        now_ts=bar_dt,
                    )
                else:
                    allowed, gate_reason = state.can_open_symbol(symbol, now_ts=bar_dt)
                if not allowed:
                    skips_by_reason[gate_reason] = skips_by_reason.get(gate_reason, 0) + 1
                    continue
            exch_tok = stock_tokens.get(symbol)
            is_momentum = _is_momentum_sector(sector)
            if not exch_tok or (not is_momentum and sector not in sector_pcts):
                continue

            cur_5m_bar = stock_5m_by_ts.get(symbol, {}).get(bar_dt)
            source_bars = stock_15m.get(symbol, []) if candle_interval == "FIFTEEN_MINUTE" else stock_5m.get(symbol, [])
            completed_bars = [b for b in source_bars if _parse_candle_dt(b[0]) < bar_dt]
            if cur_5m_bar is None or not completed_bars:
                skips_by_reason["stock_candles_unavailable"] = skips_by_reason.get("stock_candles_unavailable", 0) + 1
                continue
            visible_bars = completed_bars + [cur_5m_bar]

            exch, token = exch_tok
            cand, reason = evaluate_candle_bars(
                symbol=symbol,
                sector=sector,
                exch=exch,
                token=token,
                sector_pct=sector_pcts.get(sector, 0.0),
                candle_interval=candle_interval,
                intraday_candles=visible_bars,
                prev_close=stock_prev_close.get(symbol),
                entry_price=float(cur_5m_bar[1]),
                smart_api=None,
                state=state,
                logger=logger,
                dry_run=True,
                ignore_sector_filter=is_momentum,
                nifty_pct=sector_pcts.get("NIFTY 50"),
                slippage_pct=slip_pct,
            )
            if cand is None:
                skips_by_reason[reason] = skips_by_reason.get(reason, 0) + 1
            else:
                candidates.append(cand)

        if candidates:
            candidates.sort(
                key=lambda c: (
                    bool(c.get("is_momentum")),
                    float(c.get("sector_pct", 0.0)),
                    float(c.get("target_price", 0.0)) - float(c.get("entry_price", 0.0)),
                ),
                reverse=True,
            )
            chosen_sym, llm_reason = llm_gatekeeper.review_batch(
                candidates, state.closed_trades_snapshot(), logger
            )
            if chosen_sym is None:
                skips_by_reason["llm_rejected"] = skips_by_reason.get("llm_rejected", 0) + 1
            else:
                chosen = next((c for c in candidates if c["symbol"] == chosen_sym), candidates[0])
                trade = state.set_open_position(
                    symbol=chosen["symbol"],
                    qty=int(chosen["qty"]),
                    entry_price=float(chosen["entry_price"]),
                    token=chosen["token"],
                    exchange=chosen["exchange"],
                    sector=chosen["sector"],
                    target_price=float(chosen["target_price"]),
                    stop_loss=float(chosen["stop_loss"]),
                    entry_reason=f"{chosen['reason']} | llm={llm_reason}",
                    dry_run=True,
                    metrics=chosen,
                    now_ts=bar_dt,
                )
                log_trade_entry(logger, trade)
                # The simulated entry is at the bar open, so the entry bar's
                # high/low can already arm the stop.
                entry_bar = stock_5m_by_ts.get(chosen["symbol"], {}).get(bar_dt)
                if entry_bar is not None:
                    state.update_open_ltp(
                        chosen["symbol"],
                        float(entry_bar[4]),
                        high=float(entry_bar[2]),
                    )
                    if IMPROVED_STRATEGY:
                        new_stop = _improved_trailing_stop(
                            trade, float(entry_bar[2])
                        )
                    else:
                        new_stop = compute_breakeven_stop(
                            trade,
                            float(entry_bar[2]),
                            observed_low=float(entry_bar[3]),
                        )
                    if new_stop is not None:
                        updated = state.update_open_stop(
                            chosen["symbol"], new_stop, breakeven_armed=True
                        )
                        if updated:
                            logger.info(
                                f"[STOP-UP] {chosen['symbol']} stop moved to "
                                f"₹{new_stop:.2f} "
                                f"(entry=₹{float(trade.get('entry_price', 0.0)):.2f}, "
                                f"bar_high=₹{float(entry_bar[2]):.2f})"
                            )

    # Force-close any leftovers at end of timeline
    if timeline:
        last_dt = timeline[-1]
        for pos in state.open_positions_snapshot():
            sym = pos["symbol"]
            bar = stock_5m_by_ts.get(sym, {}).get(last_dt)
            exit_px = float(bar[4]) if bar is not None else float(pos["entry_price"])
            closed = state.close_position(
                sym,
                exit_price=slip_down(exit_px),
                exit_reason="EOD_SQUAREOFF",
                now_ts=last_dt,
            )
            if closed:
                log_trade_exit(logger, closed)

    log_session_summary(logger, state, scans_completed, skips_by_reason, label=f"SIMULATION REPORT {sim_date}")
    logger.info(f"Saved simulation JSON report to {state.path}")

    if serve_dashboard:
        ctx = RuntimeContext(state=state, logger=logger)
        ctx.smart_api = smart_api
        ctx.client_code = client_code
        ctx.dry_run = True
        ctx.mode = "SIMULATION"
        ctx.email_reporter = None  # never send emails from simulation serve mode
        ctx.phase = f"SIMULATION ({sim_date})"
        ctx.scans_completed = scans_completed
        ctx.skips_by_reason = skips_by_reason
        ctx.sector_changes = last_sector_changes
        ctx.refresh_broker_now()
        srv = start_dashboard_server(ctx, host=host, port=port)
        if srv is not None:
            logger.info(f"Simulation dashboard running at http://{host}:{port} (Ctrl+C to exit)")
            print(f"DASHBOARD_URL=http://{host}:{port}")
            try:
                while True:
                    time.sleep(2)
            except KeyboardInterrupt:
                srv.shutdown()


# =============================================================================
# Index-scaling daily workflow
#   Step 1: pre-open top-3 index selection -> candidate CSV
#   Step 2: incremental 5m cache + 5m entry rule
#   Step 3: 10m breakout monitoring for stocks that failed the 5m rule
#   Step 4: hourly NSE gainers/momentum feeder
#   Step 5: email summary after selection and after every hourly push
# =============================================================================

_NSE_API_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/120 Safari/537.36"
    ),
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "en-US,en;q=0.9",
    "Referer": "https://www.nseindia.com/",
}

INDEX_WORKFLOW_CSV_FIELDS = [
    "date",
    "index_name",
    "symbol",
    "token",
    "ltp",
    "preopen_vol",
    "stage",
]


def _nse_get_json(
    url: str,
    logger: Optional[logging.Logger] = None,
    timeout: float = 20.0,
    retries: int = 3,
) -> Optional[Any]:
    """Small resilient NSE JSON helper (indices, constituents, pre-open)."""
    last_err: Optional[Exception] = None
    for attempt in range(1, max(1, retries) + 1):
        try:
            req = urllib.request.Request(url, headers=_NSE_API_HEADERS)
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                raw = resp.read().decode("utf-8", "ignore")
            return json.loads(raw)
        except Exception as exc:  # noqa: BLE001 - network boundary
            last_err = exc
            if attempt < retries:
                time.sleep(min(5.0, 1.5 * attempt))
    if logger is not None:
        logger.warning(
            f"NSE request failed ({url}): {type(last_err).__name__}: {last_err}"
        )
    return None


def _workflow_ensure_dirs() -> None:
    INDEX_WORKFLOW_PREOPEN_CACHE_DIR.mkdir(parents=True, exist_ok=True)
    INDEX_WORKFLOW_OUTPUT_DIR.mkdir(parents=True, exist_ok=True)


def _index_slug(name: Any) -> str:
    text = re.sub(r"[^A-Z0-9]+", "_", str(name or "").strip().upper())
    return text.strip("_") or "INDEX"


def _safe_filename_stem(value: Any) -> str:
    text = re.sub(r"[^A-Za-z0-9._-]+", "_", str(value or "").strip().upper())
    return text.strip("._") or "UNKNOWN"


def fetch_nse_broad_sector_indices(
    logger: Optional[logging.Logger] = None,
) -> List[Dict[str, Any]]:
    """Fetch all NSE broad-market and sectoral indices with their % change."""
    payload = _nse_get_json("https://www.nseindia.com/api/allIndices", logger=logger)
    if not isinstance(payload, dict):
        return []
    allowed_categories = {"SECTORAL INDICES", "BROAD MARKET INDICES"}
    rows: List[Dict[str, Any]] = []
    seen: Set[str] = set()
    for item in payload.get("data") or []:
        if not isinstance(item, dict):
            continue
        category = str(item.get("key") or "").strip().upper()
        if category not in allowed_categories:
            continue
        name = str(item.get("index") or item.get("indexSymbol") or "").strip()
        if not name or "VIX" in name.upper():
            continue
        pct = _as_float(item.get("percentChange"))
        if pct is None:
            continue
        key = name.upper()
        if key in seen:
            continue
        seen.add(key)
        rows.append(
            {
                "index": name,
                "index_symbol": str(item.get("indexSymbol") or name).strip(),
                "category": category.title(),
                "pct_change": round(float(pct), 2),
                "last": _as_float(item.get("last")) or 0.0,
                "previous_close": _as_float(item.get("previousClose")) or 0.0,
                "advances": item.get("advances"),
                "declines": item.get("declines"),
                "timestamp": payload.get("timestamp"),
            }
        )
    if logger is not None:
        logger.info(
            f"NSE indices: {len(rows)} broad/sector indices "
            f"(snapshot {payload.get('timestamp')})"
        )
    return rows


def rank_top_indices(
    indices: List[Dict[str, Any]],
    top_n: int = INDEX_WORKFLOW_TOP_N,
) -> List[Dict[str, Any]]:
    """Rank indices by pre-open/intraday % change, strongest first."""
    valid = [row for row in indices if isinstance(row, dict)]
    valid.sort(
        key=lambda row: (
            float(row.get("pct_change") or 0.0),
            float(row.get("last") or 0.0),
        ),
        reverse=True,
    )
    return valid[: max(1, int(top_n))]


def _preopen_cache_path(date_str: str) -> Path:
    return INDEX_WORKFLOW_PREOPEN_CACHE_DIR / f"preopen_{date_str}.json"


def _constituents_cache_path(index_name: str, date_str: str) -> Path:
    return (
        INDEX_WORKFLOW_PREOPEN_CACHE_DIR
        / f"constituents_{_index_slug(index_name)}_{date_str}.json"
    )


def get_preopen_snapshot(
    logger: Optional[logging.Logger] = None,
    date_str: Optional[str] = None,
    force: bool = False,
    wait_for_today: bool = True,
    max_wait_sec: int = NSE_PREOPEN_WAIT_MAX_SEC,
) -> Dict[str, Any]:
    """Load today's cached pre-open snapshot, or fetch and cache it once.

    Cache file: ``cache/preopen_YYYY-MM-DD.json``. The API is only hit when
    the current trading date has no cache file (or ``force=True``).
    """
    _workflow_ensure_dirs()
    date_str = date_str or datetime.now(IST).strftime("%Y-%m-%d")
    path = _preopen_cache_path(date_str)
    if path.exists() and not force:
        try:
            cached = json.loads(path.read_text(encoding="utf-8"))
            if isinstance(cached, dict) and cached.get("date") == date_str:
                cached_preopen = cached.get("preopen") or []
                # An early/immediate run may have cached an indices-only
                # snapshot before the pre-open session produced data. Treat it
                # as a miss once the real pre-open window has closed.
                needs_refresh = bool(
                    wait_for_today
                    and not cached_preopen
                    and datetime.now(IST).time() >= NSE_PREOPEN_COLLECTION_CLOSE
                )
                if not needs_refresh:
                    if logger is not None:
                        logger.info(f"Pre-open cache hit: {path.name}")
                    return cached
        except Exception as exc:  # noqa: BLE001
            if logger is not None:
                logger.warning(f"Could not read pre-open cache {path}: {exc}")

    if logger is not None:
        logger.info(f"Pre-open cache miss for {date_str}; fetching NSE data once...")
    indices = fetch_nse_broad_sector_indices(logger=logger)
    preopen: List[Dict[str, Any]] = []
    try:
        preopen = (
            download_preopen_from_nse(
                logger=logger,
                wait_for_today=wait_for_today,
                max_wait_sec=max(0, int(max_wait_sec)),
            )
            or []
        )
    except Exception as exc:  # noqa: BLE001
        if logger is not None:
            logger.warning(f"Pre-open download failed: {type(exc).__name__}: {exc}")

    snapshot = {
        "date": date_str,
        "fetched_at": datetime.now(IST).isoformat(timespec="seconds"),
        "indices": indices,
        "preopen": preopen,
    }
    if indices or preopen:
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(snapshot, indent=2), encoding="utf-8")
        os.replace(tmp, path)
        if logger is not None:
            logger.info(
                f"Cached pre-open snapshot: {path.name} "
                f"({len(indices)} indices, {len(preopen)} pre-open stocks)"
            )
    return snapshot


def fetch_index_constituents(
    index_name: str,
    date_str: str,
    logger: Optional[logging.Logger] = None,
    force: bool = False,
    index_symbol: Optional[str] = None,
) -> List[Dict[str, Any]]:
    """Return one index's constituent stocks from NSE (cached per day).

    NSE's ``equity-stock-indices`` endpoint expects the short ``indexSymbol``
    (for example ``NIFTY MS IT TELCM``), not always the display name, so try
    the symbol first and fall back to the display name.
    """
    _workflow_ensure_dirs()
    path = _constituents_cache_path(index_name, date_str)
    if path.exists() and not force:
        try:
            cached = json.loads(path.read_text(encoding="utf-8"))
            if isinstance(cached, dict) and cached.get("date") == date_str:
                rows = cached.get("constituents")
                if isinstance(rows, list):
                    if logger is not None:
                        logger.info(
                            f"Constituents cache hit: {index_name} "
                            f"({len(rows)} stocks)"
                        )
                    return rows
        except Exception as exc:  # noqa: BLE001
            if logger is not None:
                logger.warning(f"Could not read constituents cache {path}: {exc}")

    queries: List[str] = []
    for candidate in (index_symbol, index_name):
        text = str(candidate or "").strip()
        if text and text not in queries:
            queries.append(text)

    payload: Optional[Dict[str, Any]] = None
    used_query = ""
    rows: List[Dict[str, Any]] = []
    for query in queries:
        url = (
            "https://www.nseindia.com/api/equity-stock-indices?index="
            + urllib.parse.quote(query)
        )
        payload = _nse_get_json(url, logger=logger)
        if not isinstance(payload, dict):
            continue
        parsed: List[Dict[str, Any]] = []
        for item in payload.get("data") or []:
            if not isinstance(item, dict):
                continue
            # priority == 1 is the index aggregate row, not a stock.
            try:
                if int(item.get("priority") or 0) != 0:
                    continue
            except (TypeError, ValueError):
                continue
            symbol = str(item.get("symbol") or "").strip().upper()
            if not symbol or symbol in (str(index_name).strip().upper(), str(query).strip().upper()):
                continue
            series = str(item.get("series") or "EQ").strip().upper()
            if series not in ("EQ", "BE", "BZ", "BL"):
                continue
            parsed.append(
                {
                    "symbol": symbol,
                    "series": series,
                    "ltp": _as_float(item.get("lastPrice")) or 0.0,
                    "pct_change": _as_float(item.get("pChange")) or 0.0,
                    "volume": int(
                        _as_float(item.get("totalTradedVolume")) or 0
                    ),
                }
            )
        if parsed:
            rows = parsed
            used_query = query
            break

    if rows:
        payload_out = {
            "date": date_str,
            "index": index_name,
            "index_symbol": index_symbol or index_name,
            "query": used_query,
            "fetched_at": datetime.now(IST).isoformat(timespec="seconds"),
            "timestamp": payload.get("timestamp") if isinstance(payload, dict) else None,
            "constituents": rows,
        }
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(payload_out, indent=2), encoding="utf-8")
        os.replace(tmp, path)
    if logger is not None:
        logger.info(f"Index constituents {index_name}: {len(rows)} stocks")
    return rows


def fetch_nse_equity_ltp(
    symbol: str,
    logger: Optional[logging.Logger] = None,
) -> float:
    """Return the last traded price for an NSE equity symbol (0.0 if unknown)."""
    text = str(symbol or "").strip().upper()
    if not text:
        return 0.0
    url = "https://www.nseindia.com/api/quote-equity?symbol=" + urllib.parse.quote(text)
    payload = _nse_get_json(url, logger=logger)
    if not isinstance(payload, dict):
        return 0.0
    price_info = payload.get("priceInfo")
    if isinstance(price_info, dict):
        price = _as_float(price_info.get("lastPrice"))
        if price:
            return float(price)
    metadata = payload.get("metadata")
    if isinstance(metadata, dict):
        price = _as_float(metadata.get("lastPrice"))
        if price:
            return float(price)
    return 0.0


def filter_candidates_by_price(
    rows: List[Dict[str, Any]],
    min_price: float = 0.0,
    max_price: float = 0.0,
    price_key: str = "ltp",
) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    """Apply a price band to candidate rows, keeping unknown-price rows.

    Rows with no usable price are retained: the price band cannot judge them,
    and the candle-based entry rule will still validate the trade.
    """
    lo = max(0.0, float(min_price or 0.0))
    hi = max(0.0, float(max_price or 0.0))
    kept: List[Dict[str, Any]] = []
    below: List[str] = []
    above: List[str] = []
    unknown: List[str] = []
    for row in rows or []:
        if not isinstance(row, dict):
            continue
        price = _as_float(row.get(price_key))
        symbol = str(row.get("symbol") or "")
        if price is None or price <= 0:
            unknown.append(symbol)
            kept.append(row)
            continue
        if lo and price < lo:
            below.append(symbol)
            continue
        if hi and price > hi:
            above.append(symbol)
            continue
        kept.append(row)
    summary = {
        "min_price": lo,
        "max_price": hi,
        "kept": len(kept),
        "dropped_below": len(below),
        "dropped_above": len(above),
        "unknown_price": len(unknown),
        "dropped_below_symbols": below,
        "dropped_above_symbols": above,
        "unknown_price_symbols": unknown,
    }
    return kept, summary


def build_index_candidates(
    top_indices: List[Dict[str, Any]],
    preopen_rows: List[Dict[str, Any]],
    date_str: str,
    logger: Optional[logging.Logger] = None,
    max_stocks: int = INDEX_WORKFLOW_MAX_STOCKS,
    min_price: Optional[float] = None,
    max_price: Optional[float] = None,
    smart_api: Any = None,
) -> List[Dict[str, Any]]:
    """Merge the top-3 index constituents into one deduplicated candidate list."""
    lo = INDEX_WORKFLOW_MIN_PRICE if min_price is None else float(min_price)
    hi = INDEX_WORKFLOW_MAX_PRICE if max_price is None else float(max_price)
    preopen_by_symbol: Dict[str, Dict[str, Any]] = {}
    for row in preopen_rows or []:
        if isinstance(row, dict):
            sym = _normalise_symbol(row.get("symbol"))
            if sym:
                preopen_by_symbol[sym] = row

    candidates: List[Dict[str, Any]] = []
    seen: Set[str] = set()
    for idx in top_indices:
        index_name = str(idx.get("index") or "").strip()
        if not index_name:
            continue
        for item in fetch_index_constituents(
            index_name,
            date_str,
            logger=logger,
            index_symbol=str(idx.get("index_symbol") or ""),
        ):
            symbol = _normalise_symbol(item.get("symbol"))
            if not symbol or symbol in seen:
                continue
            seen.add(symbol)
            po = preopen_by_symbol.get(symbol) or {}
            ltp = _as_float(po.get("price"))
            if not ltp:
                ltp = _as_float(item.get("ltp")) or 0.0
            if not ltp and INDEX_WORKFLOW_FETCH_MISSING_QUOTES:
                # Not in the pre-open snapshot and no constituent price: ask NSE
                # for the last traded price so the price band can still apply.
                ltp = fetch_nse_equity_ltp(symbol, logger=logger)
                time.sleep(0.2)
            vol = _as_float(po.get("volume"))
            if not vol:
                vol = _as_float(item.get("volume")) or 0.0
            candidates.append(
                {
                    "date": date_str,
                    "index_name": index_name,
                    "symbol": symbol,
                    "token": "",
                    "ltp": round(float(ltp), 2),
                    "preopen_vol": int(vol),
                    "stage": "CANDIDATE",
                    "preopen_pct": float(po.get("pct_change") or item.get("pct_change") or 0.0),
                }
            )

    if max_stocks and len(candidates) > max_stocks:
        # Keep the strongest pre-open movers, then restore index grouping.
        candidates.sort(
            key=lambda row: (float(row.get("preopen_pct") or 0.0), int(row.get("preopen_vol") or 0)),
            reverse=True,
        )
        candidates = candidates[:max_stocks]
        if logger is not None:
            logger.info(
                f"Candidate list capped to {max_stocks} strongest movers "
                f"(INDEX_WORKFLOW_MAX_STOCKS)"
            )

    tokens = load_symbol_tokens(
        [row["symbol"] for row in candidates], logger=logger
    )
    resolved: List[Dict[str, Any]] = []
    for row in candidates:
        exch, token = tokens.get(row["symbol"], ("NSE", ""))
        if not token:
            if logger is not None:
                logger.warning(
                    f"Skipping {row['symbol']}: no NSE broker token resolved"
                )
            continue
        row["exchange"] = exch or "NSE"
        row["token"] = str(token)
        resolved.append(row)

    # Last chance to resolve a price: ask the broker for names that had no
    # pre-open row and no NSE quote, so the price band can still judge them.
    if smart_api is not None and INDEX_WORKFLOW_FETCH_MISSING_QUOTES:
        for row in resolved:
            if _as_float(row.get("ltp")):
                continue
            price = fetch_ltp_safe(
                smart_api,
                str(row.get("exchange") or "NSE"),
                str(row.get("symbol") or ""),
                str(row.get("token") or ""),
                logger or logging.getLogger("mis_workflow"),
            )
            if price:
                row["ltp"] = round(float(price), 2)

    if lo or hi:
        resolved, price_summary = filter_candidates_by_price(
            resolved, min_price=lo, max_price=hi
        )
        if logger is not None:
            logger.info(
                f"Price band ₹{price_summary['min_price']:.0f}-"
                f"{price_summary['max_price']:.0f}: kept {price_summary['kept']}, "
                f"dropped {price_summary['dropped_below']} below and "
                f"{price_summary['dropped_above']} above "
                f"({price_summary['unknown_price']} unknown price kept)"
            )
            if price_summary["dropped_below_symbols"]:
                logger.info(
                    "  below band: "
                    + ", ".join(sorted(price_summary["dropped_below_symbols"]))
                )
            if price_summary["dropped_above_symbols"]:
                logger.info(
                    "  above band: "
                    + ", ".join(sorted(price_summary["dropped_above_symbols"]))
                )

    resolved = filter_candidates_by_abnormal_preopen_volume(
        resolved, date_str, min_ratio=10.0, lookback_days=5, logger=logger
    )
    resolved.sort(
        key=lambda r: (
            float(r.get("preopen_vol_ratio") or 0.0),
            float(r.get("preopen_pct") or 0.0),
            int(r.get("preopen_vol") or 0),
        ),
        reverse=True,
    )
    if len(resolved) > 12:
        resolved = resolved[:12]
        if logger is not None:
            logger.info("Pre-open candidates capped to max 12 (3x4 batches)")

    resolved.sort(key=lambda row: (row.get("index_name", ""), row.get("symbol", "")))
    if logger is not None:
        logger.info(
            f"Selected {len(resolved)} unique candidate stocks across "
            f"{len(top_indices)} indices"
        )
    return resolved


def filter_candidates_by_abnormal_preopen_volume(
    candidates: List[Dict[str, Any]],
    date_str: str,
    min_ratio: float = 1.5,
    lookback_days: int = 5,
    logger: Optional[logging.Logger] = None,
) -> List[Dict[str, Any]]:
    """Keep candidates whose pre-open volume is >= min_ratio * previous-week avg."""
    if not candidates or min_ratio <= 0:
        return candidates

    cache_files = sorted(
        p for p in INDEX_WORKFLOW_OUTPUT_DIR.glob("preopen_*.json")
        if p.stem > "preopen_" and p.stem[len("preopen_"):] < date_str
    )[-max(1, lookback_days):]

    if not cache_files:
        if logger is not None:
            logger.info(
                "Abnormal pre-open volume filter skipped: no prior preopen_*.json cache files found"
            )
        return candidates

    vol_history: Dict[str, List[float]] = {}
    for path in cache_files:
        try:
            payload = json.loads(path.read_text(encoding="utf-8"))
        except Exception:
            continue
        for item in payload.get("preopen") or []:
            sym = _normalise_symbol(item.get("symbol"))
            vol = _as_float(item.get("volume"))
            if sym and vol and vol > 0:
                vol_history.setdefault(sym, []).append(float(vol))

    kept: List[Dict[str, Any]] = []
    dropped: List[str] = []
    no_history = 0
    for row in candidates:
        sym = _normalise_symbol(row.get("symbol"))
        hist = vol_history.get(sym)
        if not hist:
            no_history += 1
            kept.append(row)
            continue
        avg_vol = sum(hist) / len(hist)
        cur_vol = float(_as_float(row.get("preopen_vol")) or 0.0)
        if avg_vol <= 0 or cur_vol >= min_ratio * avg_vol:
            row["preopen_vol_ratio"] = round(cur_vol / avg_vol, 2) if avg_vol > 0 else None
            kept.append(row)
        else:
            dropped.append(f"{sym}({cur_vol:.0f}<{min_ratio:.1f}x{avg_vol:.0f})")

    if logger is not None:
        logger.info(
            f"Abnormal pre-open volume (>={min_ratio:.1f}x {len(cache_files)}-day avg): "
            f"kept {len(kept)}, dropped {len(dropped)} ({no_history} without prior history kept)"
        )
        if dropped:
            logger.info("  dropped low pre-open vol: " + ", ".join(dropped))
    return kept


def write_candidates_csv(path: Path, rows: List[Dict[str, Any]]) -> None:
    """Write the daily candidate CSV with the required fixed columns."""
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    with tmp.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(
            handle, fieldnames=INDEX_WORKFLOW_CSV_FIELDS, extrasaction="ignore"
        )
        writer.writeheader()
        for row in sorted(
            rows, key=lambda r: (str(r.get("index_name") or ""), str(r.get("symbol") or ""))
        ):
            writer.writerow({field: row.get(field, "") for field in INDEX_WORKFLOW_CSV_FIELDS})
    os.replace(tmp, path)


class IndexWorkflowState:
    """Thread-safe candidate/stage state for the index-scaling workflow."""

    def __init__(
        self,
        date_str: str,
        rows: List[Dict[str, Any]],
        csv_path: Path,
        top_indices: Optional[List[Dict[str, Any]]] = None,
        logger: Optional[logging.Logger] = None,
    ) -> None:
        self.lock = threading.RLock()
        self.date_str = date_str
        self.rows = list(rows)
        self.csv_path = csv_path
        self.top_indices = list(top_indices or [])
        self.logger = logger
        self.entries: List[Dict[str, Any]] = []
        self._by_symbol = {
            _normalise_symbol(row.get("symbol")): row for row in self.rows
        }

    def add_row(self, row: Dict[str, Any]) -> bool:
        symbol = _normalise_symbol(row.get("symbol"))
        if not symbol:
            return False
        with self.lock:
            if symbol in self._by_symbol:
                return False
            row = dict(row)
            row["symbol"] = symbol
            self.rows.append(row)
            self._by_symbol[symbol] = row
        return True

    def get(self, symbol: Any) -> Optional[Dict[str, Any]]:
        with self.lock:
            return self._by_symbol.get(_normalise_symbol(symbol))

    def stage_of(self, symbol: Any) -> str:
        row = self.get(symbol)
        return str(row.get("stage") or "") if row else ""

    def update_stage(self, symbol: Any, stage: str, **extra: Any) -> Optional[Dict[str, Any]]:
        with self.lock:
            row = self._by_symbol.get(_normalise_symbol(symbol))
            if row is None:
                return None
            row["stage"] = stage
            row.update(extra)
            self.save_csv_locked()
            return dict(row)

    def snapshot(self) -> List[Dict[str, Any]]:
        with self.lock:
            return [dict(row) for row in self.rows]

    def active_rows(self) -> List[Dict[str, Any]]:
        with self.lock:
            return [
                dict(row)
                for row in self.rows
                if str(row.get("stage") or "") in ("CANDIDATE", "MONITOR_10M")
            ]

    def counts_by_stage(self) -> Dict[str, int]:
        with self.lock:
            counts: Dict[str, int] = {}
            for row in self.rows:
                stage = str(row.get("stage") or "UNKNOWN")
                counts[stage] = counts.get(stage, 0) + 1
            return counts

    def record_entry(self, symbol: Any, entry: Dict[str, Any]) -> None:
        with self.lock:
            self.entries.append(dict(entry))

    def save_csv_locked(self) -> None:
        write_candidates_csv(self.csv_path, self.rows)

    def save_csv(self) -> None:
        with self.lock:
            self.save_csv_locked()


# --- Incremental on-disk candle caches --------------------------------------


def candle_cache_path(symbol: Any, tag: str, date_str: str) -> Path:
    return (
        INDEX_WORKFLOW_PREOPEN_CACHE_DIR
        / f"{_safe_filename_stem(symbol)}_{tag}_{date_str}.json"
    )


def load_candle_cache(path: Path) -> List[List[Any]]:
    try:
        if not path.exists():
            return []
        data = json.loads(path.read_text(encoding="utf-8"))
        bars = data.get("candles") if isinstance(data, dict) else data
        if not isinstance(bars, list):
            return []
        out: List[List[Any]] = []
        for bar in bars:
            if isinstance(bar, (list, tuple)) and len(bar) >= 6:
                out.append(list(bar))
        return out
    except Exception:  # noqa: BLE001
        return []


def save_candle_cache(
    path: Path, bars: List[List[Any]], symbol: Any, tag: str, date_str: str
) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "symbol": str(symbol),
        "interval": tag,
        "date": date_str,
        "updated_at": datetime.now(IST).isoformat(timespec="seconds"),
        "candles": bars,
    }
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(payload), encoding="utf-8")
    os.replace(tmp, path)


def merge_candle_bars(
    existing: List[List[Any]], fresh: List[List[Any]]
) -> List[List[Any]]:
    """Deduplicate by timestamp and return a time-sorted merged series."""
    merged: Dict[str, List[Any]] = {}
    for bar in list(existing or []) + list(fresh or []):
        if not isinstance(bar, (list, tuple)) or len(bar) < 6:
            continue
        try:
            float(bar[1]), float(bar[2]), float(bar[3]), float(bar[4])
        except (TypeError, ValueError):
            continue
        merged[str(bar[0])] = list(bar)
    return [merged[key] for key in sorted(merged.keys())]


def update_incremental_candle_cache(
    symbol: str,
    token: str,
    api_interval: str,
    tag: str,
    interval_minutes: int,
    date_str: str,
    candle_fetcher: Optional[PacedCandleFetcher],
    logger: logging.Logger,
    now_ist: Optional[datetime] = None,
    exchange: str = "NSE",
) -> Tuple[List[List[Any]], bool]:
    """Fetch only missing bars (latest_cached - interval .. now) and merge.

    Returns ``(merged_bars, fetch_ok)``. ``fetch_ok`` is False when the broker
    call was skipped/failed, so the caller can retry on the next cycle.
    """
    now_ist = now_ist or datetime.now(IST)
    path = candle_cache_path(symbol, tag, date_str)
    existing = load_candle_cache(path)

    if existing:
        try:
            last_dt = _parse_candle_dt(existing[-1][0])
        except Exception:  # noqa: BLE001
            last_dt = None
        if last_dt is None:
            start_dt = datetime.combine(now_ist.date(), dt_time(9, 15), tzinfo=IST)
        else:
            start_dt = last_dt - timedelta(minutes=max(1, interval_minutes))
    else:
        start_dt = datetime.combine(now_ist.date(), dt_time(9, 15), tzinfo=IST)

    if now_ist <= start_dt:
        return existing, True
    if candle_fetcher is None or not token:
        return existing, False
    if candle_fetcher.is_in_cooldown():
        return existing, False

    payload = {
        "exchange": exchange,
        "symboltoken": str(token),
        "interval": api_interval,
        "fromdate": start_dt.strftime("%Y-%m-%d %H:%M"),
        "todate": now_ist.strftime("%Y-%m-%d %H:%M"),
    }
    fetched = candle_fetcher.fetch(payload, use_cache=False)
    if fetched is None:
        return existing, False

    merged = merge_candle_bars(existing, fetched)
    if merged != existing:
        save_candle_cache(path, merged, symbol, tag, date_str)
        logger.info(
            f"[{tag}] {symbol}: {len(existing)} -> {len(merged)} bars "
            f"(+{max(0, len(merged) - len(existing))})"
        )
    return merged, True


def _completed_bars(
    bars: List[Any], interval_minutes: int, now_ist: datetime
) -> List[Any]:
    out: List[Any] = []
    for bar in bars or []:
        try:
            start = _parse_candle_dt(bar[0])
        except Exception:  # noqa: BLE001
            continue
        if start + timedelta(minutes=interval_minutes) <= now_ist:
            out.append(bar)
    return out


def _evaluate_entry_rule(
    bars: List[Any],
    now_ist: Optional[datetime],
    bar_minutes: int,
    min_bars: int,
    label: str,
) -> Dict[str, Any]:
    """Breakout + volume + RSI + VWAP + MACD gate for any bar size."""
    now_ist = now_ist or datetime.now(IST)
    reg = _completed_bars(
        filter_regular_session_candles(bars or []), bar_minutes, now_ist
    )
    need = max(3, min_bars)
    if len(reg) < need:
        return {
            "passed": False,
            "sufficient": False,
            "reason": f"insufficient_{label}_bars_{len(reg)}/{need}",
        }

    closes = [float(bar[4]) for bar in reg]
    last = reg[-1]
    last_close = closes[-1]
    prior = reg[:-1]
    look = max(2, INDEX_WORKFLOW_5M_LOOKBACK)
    window = prior[-look:]
    prior_high = max(float(bar[2]) for bar in window)
    breakout_pct = _compute_pct_change(prior_high, last_close)

    prior_vols = [float(bar[5]) for bar in prior[-10:] if float(bar[5]) > 0]
    avg_vol = sum(prior_vols) / len(prior_vols) if prior_vols else 0.0
    vol_ratio = (float(last[5]) / avg_vol) if avg_vol > 0 else 0.0

    vwap = compute_vwap(prior) or compute_vwap(reg)
    vwap_ext = _compute_pct_change(vwap, last_close) if vwap else 0.0
    rsi = compute_rsi(closes)
    macd = compute_macd(closes)
    macd_ok = False
    macd_state = "unavailable"
    if macd:
        macd_ok, macd_state = _macd_entry_signal(
            float(macd["macd"]),
            float(macd["signal"]),
            float(macd["histogram"]),
            float(macd["prev_histogram"]),
            float(macd["prev_macd"]),
            last_close,
        )

    checks = {
        "breakout": bool(
            last_close > prior_high and breakout_pct >= MIN_BREAKOUT_PCT
        ),
        "volume": bool(
            vol_ratio >= MIN_VOLUME_RATIO and float(last[5]) >= MIN_BAR_VOLUME
        ),
        "rsi": bool(rsi is not None and MIN_RSI <= float(rsi) <= MAX_RSI),
        "vwap": bool(
            vwap is not None
            and last_close > vwap
            and vwap_ext <= MAX_VWAP_EXT_PCT
        ),
        "macd": bool(macd_ok),
    }
    passed = all(checks.values())
    failed = [name for name, ok in checks.items() if not ok]
    passed_names = [name for name, ok in checks.items() if ok]
    # Per-condition detail for logs/dashboard (especially 09:40-10:30 entry window).
    condition_details = {
        "breakout": {
            "ok": checks["breakout"],
            "close": round(last_close, 2),
            "prior_high": round(prior_high, 2),
            "breakout_pct": round(breakout_pct, 3),
            "min_breakout_pct": MIN_BREAKOUT_PCT,
        },
        "volume": {
            "ok": checks["volume"],
            "last_volume": int(float(last[5])),
            "avg_volume": round(avg_vol, 2),
            "volume_ratio": round(vol_ratio, 2),
            "min_volume_ratio": MIN_VOLUME_RATIO,
            "min_bar_volume": MIN_BAR_VOLUME,
        },
        "rsi": {
            "ok": checks["rsi"],
            "rsi": round(float(rsi), 2) if rsi is not None else None,
            "min_rsi": MIN_RSI,
            "max_rsi": MAX_RSI,
        },
        "vwap": {
            "ok": checks["vwap"],
            "close": round(last_close, 2),
            "vwap": round(float(vwap), 2) if vwap else None,
            "vwap_ext_pct": round(vwap_ext, 2),
            "max_vwap_ext_pct": MAX_VWAP_EXT_PCT,
        },
        "macd": {
            "ok": checks["macd"],
            "state": macd_state,
            "macd": round(float(macd["macd"]), 4) if macd else None,
            "signal": round(float(macd["signal"]), 4) if macd else None,
            "histogram": round(float(macd["histogram"]), 4) if macd else None,
        },
    }
    condition_lines = []
    for name, detail in condition_details.items():
        mark = "PASS" if detail.get("ok") else "FAIL"
        info = ", ".join(f"{k}={v}" for k, v in detail.items() if k != "ok")
        condition_lines.append(f"{name.upper()}={mark} ({info})")
    return {
        "passed": passed,
        "sufficient": True,
        "price": round(last_close, 2),
        "reason": "ok" if passed else f"{label}_" + "_".join(failed),
        "checks": checks,
        "failed_conditions": failed,
        "passed_conditions": passed_names,
        "condition_details": condition_details,
        "condition_lines": condition_lines,
        "condition_summary": " | ".join(condition_lines),
        "breakout_pct": round(breakout_pct, 3),
        "volume_ratio": round(vol_ratio, 2),
        "rsi": round(float(rsi), 2) if rsi is not None else None,
        "vwap": round(float(vwap), 2) if vwap else None,
        "vwap_ext_pct": round(vwap_ext, 2),
        "macd_state": macd_state,
        "bar_time": str(last[0]),
    }


def evaluate_5m_entry(
    bars: List[Any], now_ist: Optional[datetime] = None
) -> Dict[str, Any]:
    """5m breakout + volume + RSI + VWAP + MACD entry rule."""
    return _evaluate_entry_rule(
        bars,
        now_ist,
        bar_minutes=5,
        min_bars=INDEX_WORKFLOW_5M_MIN_BARS,
        label="5m",
    )


def evaluate_3m_entry(
    bars: List[Any], now_ist: Optional[datetime] = None
) -> Dict[str, Any]:
    """3m fallback entry rule used while the 5m series is still incomplete."""
    return _evaluate_entry_rule(
        bars,
        now_ist,
        bar_minutes=3,
        min_bars=INDEX_WORKFLOW_3M_MIN_BARS,
        label="3m",
    )


def _is_entry_failure_log_window(now_ist: Optional[datetime]) -> bool:
    """Window where user wants per-condition failure visibility (09:40-10:30 IST)."""
    now_ist = now_ist or datetime.now(IST)
    t = now_ist.time()
    return dt_time(9, 40) <= t <= dt_time(10, 30)


def _log_entry_condition_failure(
    logger: logging.Logger,
    ctx: Optional["DashboardState"],
    *,
    symbol: str,
    label: str,
    result: Dict[str, Any],
    stage: str,
    now_ist: Optional[datetime] = None,
) -> None:
    """Print each entry condition (PASS/FAIL) to logs and record for dashboard."""
    now_ist = now_ist or datetime.now(IST)
    if not _is_entry_failure_log_window(now_ist):
        return
    lines = result.get("condition_lines") or []
    details = result.get("condition_details") or {}
    failed = result.get("failed_conditions") or []
    passed = result.get("passed_conditions") or []
    summary = result.get("condition_summary") or result.get("reason") or "entry_failed"
    logger.info(
        "[ENTRY FAIL %s] %s %s price=%s bar=%s passed=%s failed=%s reason=%s",
        label.upper(), symbol, stage, result.get("price"), result.get("bar_time"),
        passed, failed or ["unknown"], result.get("reason"),
    )
    for line in lines:
        logger.info("[ENTRY FAIL %s] %s | %s", label.upper(), symbol, line)
    if ctx is not None:
        try:
            ctx.record_scan_event({
                "time": now_ist.strftime("%Y-%m-%d %H:%M:%S IST"),
                "symbol": symbol,
                "status": "ENTRY_CONDITION_FAIL",
                "reason": summary,
                "bucket": f"{label.upper()} {stage} 09:40-10:30",
                "failed_conditions": failed,
                "passed_conditions": passed,
                "condition_details": details,
                "condition_lines": lines,
                "price": result.get("price"),
                "bar_time": result.get("bar_time"),
            })
        except Exception:
            pass


def evaluate_10m_breakout(
    bars: List[Any], now_ist: Optional[datetime] = None
) -> Dict[str, Any]:
    """10m breakout/momentum rule for stocks parked in monitor_10m."""
    now_ist = now_ist or datetime.now(IST)
    reg = _completed_bars(
        filter_regular_session_candles(bars or []), 10, now_ist
    )
    need = max(3, INDEX_WORKFLOW_10M_MIN_BARS)
    if len(reg) < need:
        return {
            "passed": False,
            "sufficient": False,
            "reason": f"insufficient_10m_bars_{len(reg)}/{need}",
        }

    closes = [float(bar[4]) for bar in reg]
    last = reg[-1]
    last_close = closes[-1]
    prior = reg[:-1]
    look = max(2, INDEX_WORKFLOW_10M_LOOKBACK)
    window = prior[-look:]
    prior_high = max(float(bar[2]) for bar in window)
    breakout_pct = _compute_pct_change(prior_high, last_close)

    prior_vols = [float(bar[5]) for bar in prior[-10:] if float(bar[5]) > 0]
    avg_vol = sum(prior_vols) / len(prior_vols) if prior_vols else 0.0
    vol_ratio = (float(last[5]) / avg_vol) if avg_vol > 0 else 0.0
    vwap = compute_vwap(prior) or compute_vwap(reg)
    rsi = compute_rsi(closes)
    slope_up = len(closes) >= 2 and closes[-1] > closes[-2]

    checks = {
        "breakout": bool(
            last_close > prior_high and breakout_pct >= MIN_BREAKOUT_PCT
        ),
        "volume": bool(vol_ratio >= 1.0 and float(last[5]) > 0),
        "vwap": bool(vwap is not None and last_close > vwap),
        "rsi": bool(
            rsi is not None and float(rsi) >= INDEX_WORKFLOW_10M_MIN_RSI
        ),
        "momentum": bool(slope_up),
    }
    passed = all(checks.values())
    failed = [name for name, ok in checks.items() if not ok]
    return {
        "passed": passed,
        "sufficient": True,
        "price": round(last_close, 2),
        "reason": "ok" if passed else "10m_" + "_".join(failed),
        "checks": checks,
        "breakout_pct": round(breakout_pct, 3),
        "volume_ratio": round(vol_ratio, 2),
        "rsi": round(float(rsi), 2) if rsi is not None else None,
        "vwap": round(float(vwap), 2) if vwap else None,
        "bar_time": str(last[0]),
    }


def _workflow_try_entry(
    ctx: RuntimeContext,
    workflow: IndexWorkflowState,
    row: Dict[str, Any],
    entry_price: float,
    now_ist: datetime,
    signal: str,
    logger: logging.Logger,
) -> Tuple[bool, str]:
    """Enter one workflow candidate, respecting DRY_RUN, cutoff and limits."""
    symbol = str(row.get("symbol") or "")
    if entry_price <= 0:
        return False, "invalid_price"
    if now_ist.time() > INDEX_WORKFLOW_ENTRY_CUTOFF:
        return False, "after_entry_cutoff"

    state = ctx.state
    open_positions = state.open_positions_snapshot()
    if any(str(pos.get("symbol")) == symbol for pos in open_positions):
        workflow.update_stage(symbol, "ENTERED")
        return False, "already_open"
    if len(open_positions) >= MAX_CONCURRENT_POSITIONS:
        return False, "max_concurrent_reached"

    qty, _budget, _exposure = calculate_order_qty(
        ctx.smart_api,
        entry_price,
        logger,
        dry_run=ctx.dry_run,
        committed_margin=state.committed_margin(),
    )
    if qty < MIN_AFFORDABLE_SHARES:
        return False, "insufficient_margin"

    stop_loss = round(entry_price * (1.0 - STOP_LOSS_MIN_PCT), 2)
    target_price = round(
        entry_price
        + max(
            MIN_TARGET_PER_SHARE,
            entry_price * STOP_LOSS_MIN_PCT * TARGET_RR_MULTIPLE,
        ),
        2,
    )

    order_id = ""
    if not ctx.dry_run and ctx.smart_api is not None:
        ok, order_id = _place_mis_order(
            ctx.smart_api,
            str(row.get("exchange") or "NSE"),
            symbol,
            str(row.get("token") or ""),
            "BUY",
            int(qty),
            logger,
        )
        if not ok:
            return False, "order_rejected"

    trade = state.set_open_position(
        symbol=symbol,
        qty=int(qty),
        entry_price=float(entry_price),
        token=str(row.get("token") or ""),
        exchange=str(row.get("exchange") or "NSE"),
        sector=str(row.get("index_name") or ""),
        target_price=float(target_price),
        stop_loss=float(stop_loss),
        entry_reason=f"INDEX_WORKFLOW_{signal}",
        order_id=order_id,
        dry_run=ctx.dry_run,
        metrics={
            "strategy": "INDEX_WORKFLOW",
            "signal": signal,
            "index_name": row.get("index_name"),
        },
        now_ts=now_ist,
    )
    log_trade_entry(logger, trade, ctx)

    entry = {
        "symbol": symbol,
        "signal": signal,
        "entry_price": round(float(entry_price), 2),
        "entry_time": now_ist.strftime("%Y-%m-%d %H:%M:%S"),
        "qty": int(qty),
        "target": target_price,
        "stop": stop_loss,
        "mode": "DRY_RUN" if ctx.dry_run else "LIVE",
    }
    workflow.record_entry(symbol, entry)
    workflow.update_stage(
        symbol,
        "ENTERED",
        entry_price=entry["entry_price"],
        entry_time=entry["entry_time"],
    )
    logger.info(
        f"[WORKFLOW] ENTERED {symbol} @ ₹{entry_price:.2f} "
        f"({signal}, qty={qty}, mode={entry['mode']}, {entry['entry_time']} IST)"
    )
    return True, "entered"


def _workflow_email_content(
    workflow: IndexWorkflowState, title: str, now_ist: Optional[datetime] = None
) -> Tuple[str, str]:
    now_ist = now_ist or datetime.now(IST)
    rows = workflow.snapshot()
    top = workflow.top_indices
    entered = [row for row in rows if row.get("stage") == "ENTERED"]
    monitoring = [row for row in rows if row.get("stage") == "MONITOR_10M"]
    candidates = [row for row in rows if row.get("stage") == "CANDIDATE"]
    counts = workflow.counts_by_stage()

    lines: List[str] = [
        title,
        f"Time: {now_ist.strftime('%Y-%m-%d %H:%M:%S')} IST",
        "",
        "TOP 3 INDICES BY PRE-OPEN / DAY % CHANGE",
    ]
    for pos, idx in enumerate(top, start=1):
        lines.append(
            f"  {pos}. {idx.get('index')}  {float(idx.get('pct_change') or 0):+.2f}%"
            f"  (last {idx.get('last')}, {idx.get('category')})"
        )

    lines.extend(["", f"SELECTED STOCKS ({len(rows)})"])
    for row in rows:
        lines.append(
            f"  {row.get('symbol'):<14} {str(row.get('index_name')):<18} "
            f"₹{float(row.get('ltp') or 0):.2f}  vol={row.get('preopen_vol')}  "
            f"{row.get('stage')}"
        )

    lines.extend(["", f"STOCKS THAT PASSED 5m ENTRY ({len(entered)})"])
    if entered:
        for row in entered:
            lines.append(
                f"  {row.get('symbol')} @ ₹{row.get('entry_price')} "
                f"at {row.get('entry_time')}"
            )
    else:
        lines.append("  (none yet)")

    lines.extend(["", f"STOCKS UNDER 10m MONITORING ({len(monitoring)})"])
    if monitoring:
        for row in monitoring:
            lines.append(f"  {row.get('symbol')} ({row.get('index_name')})")
    else:
        lines.append("  (none)")

    if candidates:
        lines.extend(["", f"STILL AWAITING 5m EVALUATION ({len(candidates)})"])
        lines.append("  " + ", ".join(str(row.get("symbol")) for row in candidates))

    lines.extend(
        [
            "",
            "Stage counts: "
            + ", ".join(f"{key}={value}" for key, value in sorted(counts.items())),
            "",
            "CSV attachment: " + workflow.csv_path.name,
        ]
    )
    text_body = "\n".join(lines)

    def _table(headers: List[str], body: List[List[Any]]) -> str:
        head = "".join(f"<th>{_html_escape(h)}</th>" for h in headers)
        rows_html = "".join(
            "<tr>"
            + "".join(f"<td>{_html_escape(cell)}</td>" for cell in body_row)
            + "</tr>"
            for body_row in body
        )
        return f"<table border='1' cellspacing='0' cellpadding='4'><tr>{head}</tr>{rows_html}</table>"

    html_parts = [
        f"<h2>{_html_escape(title)}</h2>",
        f"<p>Time: {_html_escape(now_ist.strftime('%Y-%m-%d %H:%M:%S'))} IST</p>",
        "<h3>Top 3 indices by pre-open / day % change</h3>",
        _table(
            ["#", "Index", "% Change", "Last", "Category"],
            [
                [pos, idx.get("index"), f"{float(idx.get('pct_change') or 0):+.2f}%", idx.get("last"), idx.get("category")]
                for pos, idx in enumerate(top, start=1)
            ],
        ),
        f"<h3>Selected stocks ({len(rows)})</h3>",
        _table(
            ["Symbol", "Index", "LTP", "Pre-open Vol", "Stage"],
            [
                [row.get("symbol"), row.get("index_name"), row.get("ltp"), row.get("preopen_vol"), row.get("stage")]
                for row in rows
            ],
        ),
        f"<h3>Stocks that passed 5m entry ({len(entered)})</h3>",
        _table(
            ["Symbol", "Entry Price", "Entry Time"],
            [[row.get("symbol"), row.get("entry_price"), row.get("entry_time")] for row in entered],
        )
        if entered
        else "<p>(none yet)</p>",
        f"<h3>Stocks under 10m monitoring ({len(monitoring)})</h3>",
        _table(
            ["Symbol", "Index"],
            [[row.get("symbol"), row.get("index_name")] for row in monitoring],
        )
        if monitoring
        else "<p>(none)</p>",
        "<p>Stage counts: "
        + _html_escape(", ".join(f"{key}={value}" for key, value in sorted(counts.items())))
        + "</p>",
        f"<p>CSV attachment: {_html_escape(workflow.csv_path.name)}</p>",
    ]
    return text_body, "".join(html_parts)


def send_index_workflow_email(
    workflow: IndexWorkflowState,
    title: str,
    logger: logging.Logger,
    to_addr: Optional[str] = None,
    now_ist: Optional[datetime] = None,
) -> bool:
    """Email the workflow summary with the candidate CSV attached."""
    if not (EMAIL_REPORTING_ENABLED and _email_reporting_configured()):
        logger.warning(
            f"[EMAIL] workflow email skipped (enabled={EMAIL_REPORTING_ENABLED}, "
            f"configured={_email_reporting_configured()})"
        )
        return False
    recipients = [
        addr.strip()
        for addr in str(to_addr or INDEX_WORKFLOW_EMAIL_TO or EMAIL_TO).split(",")
        if addr.strip()
    ]
    if not recipients:
        logger.warning("[EMAIL] workflow email skipped: no recipient configured")
        return False

    text_body, html_body = _workflow_email_content(workflow, title, now_ist=now_ist)
    subject = f"{EMAIL_SUBJECT_PREFIX} {title}"
    message = MIMEMultipart("mixed")
    message["Subject"] = subject
    message["From"] = EMAIL_FROM or EMAIL_SMTP_USER
    message["To"] = ", ".join(recipients)

    alternative = MIMEMultipart("alternative")
    alternative.attach(MIMEText(text_body, "plain", "utf-8"))
    alternative.attach(MIMEText(html_body, "html", "utf-8"))
    message.attach(alternative)

    if workflow.csv_path.exists():
        attachment = MIMEText(
            workflow.csv_path.read_text(encoding="utf-8"), "csv", "utf-8"
        )
        attachment.add_header(
            "Content-Disposition",
            "attachment",
            filename=workflow.csv_path.name,
        )
        message.attach(attachment)

    try:
        with smtplib.SMTP(
            EMAIL_SMTP_HOST, EMAIL_SMTP_PORT, timeout=EMAIL_TIMEOUT_SEC
        ) as server:
            server.ehlo()
            server.starttls()
            server.ehlo()
            server.login(EMAIL_SMTP_USER, EMAIL_SMTP_APP_PASSWORD)
            server.sendmail(message["From"], recipients, message.as_string())
        logger.info(f"[EMAIL] workflow email sent: {subject} -> {', '.join(recipients)}")
        return True
    except Exception as exc:  # noqa: BLE001
        logger.warning(
            f"[EMAIL] workflow email failed: {type(exc).__name__}: {exc}"
        )
        return False


def _run_hourly_momentum_feeder(
    workflow: IndexWorkflowState,
    logger: logging.Logger,
    now_ist: datetime,
) -> int:
    """Fetch NSE gainers, add net-new movers to monitor_10m, and email."""
    movers = fetch_nse_movers(logger=logger, top_n=NSE_MOVERS_TOP_STOCKS)
    added: List[str] = []
    if movers:
        tokens = load_symbol_tokens(
            [str(row.get("symbol") or "") for row in movers], logger=logger
        )
        for mover in movers:
            symbol = _normalise_symbol(mover.get("symbol"))
            if not symbol:
                continue
            existing_stage = workflow.stage_of(symbol)
            if existing_stage in ("ENTERED", "MONITOR_10M"):
                continue
            if existing_stage == "CANDIDATE":
                # Already selected; do not duplicate the CSV row.
                continue
            exch, token = tokens.get(symbol, ("NSE", ""))
            if not token:
                continue
            inserted = workflow.add_row(
                {
                    "date": workflow.date_str,
                    "index_name": "MOMENTUM",
                    "symbol": symbol,
                    "token": str(token),
                    "exchange": exch or "NSE",
                    "ltp": round(float(mover.get("price") or 0.0), 2),
                    "preopen_vol": int(mover.get("volume") or 0),
                    "stage": "MONITOR_10M",
                    "preopen_pct": float(mover.get("pct_change") or 0.0),
                }
            )
            if inserted:
                added.append(symbol)
    workflow.save_csv()
    logger.info(
        f"[HOURLY] momentum feeder {now_ist.strftime('%H:%M')} IST: "
        f"{len(movers)} NSE movers, {len(added)} net-new -> monitor_10m"
        + (f" ({', '.join(added)})" if added else "")
    )
    send_index_workflow_email(
        workflow,
        f"Hourly Momentum Push {now_ist.strftime('%H:%M')} IST "
        f"({len(added)} new)",
        logger,
        now_ist=now_ist,
    )
    return len(added)


def run_index_scaling_workflow(
    host: str = DASHBOARD_HOST,
    port: int = DASHBOARD_PORT,
    live_mode: bool = False,
    immediate: bool = False,
    select_only: bool = False,
    force_preopen: bool = False,
) -> int:
    """Run the full daily index-scaling workflow (or just the selection step)."""
    logger, log_path = setup_daily_logger("mis_index_workflow")
    now_ist = datetime.now(IST)
    date_str = now_ist.strftime("%Y-%m-%d")
    logger.info(
        f"Index-scaling workflow start | date={date_str} | log={log_path} | "
        f"DRY_RUN={not live_mode} | select_only={select_only} | "
        f"immediate={immediate}"
    )

    # Start dashboard immediately so GUI is available while we wait for pre-open/scanner.
    state = DailyTradeState()
    ctx = RuntimeContext(state=state, logger=logger)
    ctx.dry_run = not live_mode
    ctx.mode = "LIVE" if live_mode else "DRY_RUN"
    ctx.phase = "STARTING"
    dashboard_srv = start_dashboard_server(ctx, host=host, port=port)
    dashboard_url = f"http://{host}:{port}"
    if dashboard_srv is not None:
        logger.info(f"Browser dashboard running at {dashboard_url}")
        print(f"DASHBOARD_URL={dashboard_url}")
        # Best-effort auto-open on Android/Termux.
        try:
            import shutil, subprocess
            opened = False
            if shutil.which("termux-open-url"):
                subprocess.Popen(["termux-open-url", dashboard_url], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                opened = True
            elif shutil.which("am"):
                subprocess.Popen(["am", "start", "-a", "android.intent.action.VIEW", "-d", dashboard_url], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                opened = True
            elif shutil.which("xdg-open"):
                subprocess.Popen(["xdg-open", dashboard_url], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                opened = True
            if opened:
                logger.info(f"Opened dashboard in browser: {dashboard_url}")
        except Exception as e:
            logger.debug(f"Could not auto-open browser: {e}")

    # Login early so broker balance/funds are visible in GUI.
    smart_api, client_code = login_smartapi(logger)
    if smart_api is None or not hasattr(smart_api, "getCandleData"):
        logger.error("Broker login failed / candle API unavailable; stopping workflow.")
        return 1
    ctx.smart_api = smart_api
    ctx.client_code = client_code
    try:
        ctx.refresh_broker_now()
        logger.info("Broker snapshot refreshed for dashboard (funds/holdings/positions).")
    except Exception as e:
        logger.warning(f"Initial broker snapshot refresh failed: {e}")

    # First run positive-news feeder (negative ignored), then wait for pre-open market.
    news_rows: List[Dict[str, Any]] = []
    try:
        ctx.phase = "NEWS_FEEDER"
        import scanner as _news_scanner
        logger.info("Running positive market-news feeder first (negative ignored)...")
        news_rows = _news_scanner.get_positive_market_news_stocks(min_score=7)
        news_rows = [r for r in (news_rows or []) if str(r.get("bias", "")).upper() == "BUY"]
        if news_rows:
            logger.info(
                "News feeder: %d POSITIVE stocks: %s",
                len(news_rows),
                ", ".join(f"{r.get('raw_ticker')}({r.get('score')})" for r in news_rows),
            )
        else:
            logger.info("News feeder: no positive market-news stocks found.")
    except Exception as e:
        logger.warning(f"News feeder skipped: {e}")

    if not immediate:
        target_dt = datetime.combine(
            now_ist.date(), NSE_PREOPEN_COLLECTION_CLOSE, tzinfo=IST
        )
        if now_ist < target_dt:
            wait_sec = int((target_dt - now_ist).total_seconds())
            ctx.phase = "WAITING_PREOPEN"
            logger.info(
                f"News feeder done. Waiting {wait_sec}s for NSE pre-open collection to close "
                f"({NSE_PREOPEN_COLLECTION_CLOSE.strftime('%H:%M')} IST)..."
            )
            while datetime.now(IST) < target_dt:
                # keep broker funds fresh on dashboard while waiting
                try:
                    if int(time.monotonic() - ctx.last_broker_refresh_ts) >= 120:
                        ctx.refresh_broker_now()
                except Exception:
                    pass
                time.sleep(min(30, max(1, int((target_dt - datetime.now(IST)).total_seconds()))))

    snapshot = get_preopen_snapshot(
        logger=logger,
        date_str=date_str,
        force=force_preopen,
        wait_for_today=not immediate,
        max_wait_sec=NSE_PREOPEN_WAIT_MAX_SEC if not immediate else 0,
    )
    top_indices = rank_top_indices(snapshot.get("indices") or [])
    if not top_indices:
        logger.error("No NSE index data available; cannot select top indices.")
        return 1
    logger.info("Top indices by % change:")
    for pos, idx in enumerate(top_indices, start=1):
        logger.info(
            f"  {pos}. {idx.get('index')} {float(idx.get('pct_change') or 0):+.2f}% "
            f"({idx.get('category')})"
        )

    candidates = build_index_candidates(
        top_indices,
        snapshot.get("preopen") or [],
        date_str,
        logger=logger,
        smart_api=None,
    )

    # Merge positive-news feeder stocks into candidates alongside pre-open/index picks (negative ignored).
    # Apply a strict price band to news-feeder picks to avoid illiquid penny/very-high-price names.
    NEWS_FEEDER_MIN_PRICE: float = 100.0
    NEWS_FEEDER_MAX_PRICE: float = 1500.0
    if news_rows:
        existing = {_normalise_symbol(r.get("symbol")) for r in candidates}
        added_news = []
        for nr in news_rows:
            sym = _normalise_symbol(nr.get("raw_ticker") or nr.get("symbol"))
            if not sym or sym in existing:
                continue
            candidates.append({
                "date": date_str,
                "index_name": "NEWS_POSITIVE",
                "symbol": sym,
                "token": "",
                "ltp": 0.0,
                "preopen_vol": 0,
                "stage": "CANDIDATE",
                "preopen_pct": 0.0,
                "news_score": nr.get("score"),
                "news_catalyst": nr.get("catalyst"),
                "news_company": nr.get("company"),
            })
            existing.add(sym)
            added_news.append(sym)
        if added_news:
            logger.info("Merged positive news feeder into candidates (%d): %s", len(added_news), ", ".join(added_news))
            # Resolve tokens for added news symbols so workflow can fetch candles.
            try:
                news_token_map = load_symbol_tokens(added_news, logger=logger)
            except Exception as e:
                news_token_map = {}
                logger.warning(f"News feeder token resolution failed: {e}")
            for row in candidates:
                sym = _normalise_symbol(row.get("symbol"))
                if sym in news_token_map and not row.get("token"):
                    exch, tok = news_token_map[sym]
                    row["exchange"] = exch
                    row["token"] = tok

            # Price filter (100-1500) for NEWS_POSITIVE candidates using live quotes.
            news_rows_with_token = [
                r for r in candidates
                if str(r.get("index_name")) == "NEWS_POSITIVE" and str(r.get("token") or "").strip()
            ]
            news_quotes: Dict[str, Dict[str, Any]] = {}
            if news_rows_with_token and smart_api is not None:
                try:
                    exch_tokens: Dict[str, List[str]] = {}
                    for r in news_rows_with_token:
                        exch = str(r.get("exchange") or "NSE")
                        tok = str(r.get("token") or "").strip()
                        if tok:
                            exch_tokens.setdefault(exch, []).append(tok)
                    news_quotes = fetch_market_quotes(
                        smart_api, exch_tokens, logger=logger, mode="FULL", batch_size=QUOTE_BATCH_SIZE
                    )
                except Exception as e:
                    logger.warning(f"News feeder price quote fetch failed (will keep unknown-price rows): {e}")

            kept_candidates: List[Dict[str, Any]] = []
            dropped_price: List[str] = []
            unknown_price: List[str] = []
            for row in candidates:
                if str(row.get("index_name")) != "NEWS_POSITIVE":
                    kept_candidates.append(row)
                    continue
                sym = _normalise_symbol(row.get("symbol"))
                tok = str(row.get("token") or "").strip()
                q = news_quotes.get(tok) if tok else None
                ltp = _quote_float(q, "ltp", "last traded price", "close", "ltpPrice")
                if ltp is None:
                    ltp = _as_float(row.get("ltp"))
                if ltp is not None and ltp > 0:
                    row["ltp"] = round(float(ltp), 2)
                    if ltp < NEWS_FEEDER_MIN_PRICE or ltp > NEWS_FEEDER_MAX_PRICE:
                        dropped_price.append(f"{sym}({ltp:.1f})")
                        existing.discard(sym)
                        continue
                else:
                    # No live price available: drop news-feeder row (cannot confirm 100-1500 band).
                    unknown_price.append(sym)
                    existing.discard(sym)
                    continue
                kept_candidates.append(row)

            candidates = kept_candidates
            if dropped_price:
                logger.info(
                    "News feeder price filter %.0f-%.0f dropped %d: %s",
                    NEWS_FEEDER_MIN_PRICE, NEWS_FEEDER_MAX_PRICE, len(dropped_price), ", ".join(dropped_price[:20]),
                )
            if unknown_price:
                logger.info(
                    "News feeder price filter %.0f-%.0f dropped %d unknown-price symbols: %s",
                    NEWS_FEEDER_MIN_PRICE, NEWS_FEEDER_MAX_PRICE, len(unknown_price), ", ".join(unknown_price[:20]),
                )
            kept_news = [str(r.get("symbol")) for r in candidates if str(r.get("index_name")) == "NEWS_POSITIVE"]
            logger.info(
                "News feeder after price filter (%.0f-%.0f): kept %d: %s",
                NEWS_FEEDER_MIN_PRICE, NEWS_FEEDER_MAX_PRICE, len(kept_news), ", ".join(kept_news[:30]),
            )
        else:
            logger.info("News feeder: no new positive symbols to merge (already in candidates).")
    csv_path = INDEX_WORKFLOW_OUTPUT_DIR / f"mis_candidates_{date_str}.csv"
    workflow = IndexWorkflowState(
        date_str=date_str,
        rows=candidates,
        csv_path=csv_path,
        top_indices=top_indices,
        logger=logger,
    )
    workflow.save_csv()
    logger.info(f"Candidate CSV written: {csv_path} ({len(candidates)} rows)")
    send_index_workflow_email(
        workflow,
        f"Pre-open Top-{len(top_indices)} Indices & {len(candidates)} Candidates",
        logger,
        now_ist=now_ist,
    )

    if select_only:
        logger.info("Selection-only run complete.")
        return 0

    if not candidates:
        logger.error("No candidate stocks resolved; nothing to trade.")
        return 1

    # Broker already logged in earlier (before pre-open wait) so GUI can show balance.
    candle_fetcher = PacedCandleFetcher(
        smart_api.getCandleData,
        logger=logger,
        min_interval_sec=max(CANDLE_MIN_INTERVAL_SEC, 6.0),
        cooldown_sec=max(RATE_LIMIT_COOLDOWN_SEC, 60.0),
        max_cooldown_sec=max(MAX_RATE_LIMIT_COOLDOWN_SEC, 300.0),
        max_per_minute=min(CANDLE_MAX_PER_MINUTE, 12),
        max_per_hour=min(CANDLE_MAX_PER_HOUR, 500),
        state_path=LOG_DIR / "candle_rate_limit_state.json",
    )
    ctx.candle_fetcher = candle_fetcher
    ctx.email_reporter = EmailReporter(ctx, logger=logger)
    ctx.phase = "RUNNING"
    try:
        ctx.refresh_broker_now()
        logger.info("Broker snapshot refreshed for dashboard (funds/holdings/positions).")
    except Exception as e:
        logger.warning(f"Initial broker snapshot refresh failed: {e}")

    next_hourly = datetime.combine(
        now_ist.date(), INDEX_WORKFLOW_HOURLY_START, tzinfo=IST
    )
    if now_ist >= next_hourly:
        while next_hourly <= now_ist:
            next_hourly += timedelta(seconds=INDEX_WORKFLOW_HOURLY_INTERVAL_SEC)

    last_bucket = ""
    ran_0940_vol_gainers = now_ist.time() >= dt_time(9, 40)
    candidate_batches_run = 0
    try:
        while True:
            now_ist = datetime.now(IST)
            if now_ist.time() >= MARKET_CLOSE:
                logger.info("Market close reached; ending index workflow.")
                break

            if state.open_positions_snapshot():
                _monitor_open_positions(
                    ctx,
                    now_ist.time(),
                    force_squareoff=now_ist.time() >= SQUAREOFF_TIME,
                )

            if (
                next_hourly is not None
                and now_ist >= next_hourly
                and now_ist.time() <= INDEX_WORKFLOW_HOURLY_END
            ):
                _run_hourly_momentum_feeder(workflow, logger, now_ist)
                next_hourly += timedelta(seconds=INDEX_WORKFLOW_HOURLY_INTERVAL_SEC)

            if not ran_0940_vol_gainers and now_ist.time() >= dt_time(9, 40):
                ran_0940_vol_gainers = True
                logger.info("[09:40] Fetching top volume gainers for entry/10m monitoring...")
                _run_hourly_momentum_feeder(workflow, logger, now_ist)

            if now_ist.time() < dt_time(9, 15):
                time.sleep(min(INDEX_WORKFLOW_POLL_SEC, 20.0))
                continue

            bucket = f"{now_ist.strftime('%Y-%m-%d_%H')}_{now_ist.minute // 5}"
            if bucket == last_bucket:
                time.sleep(INDEX_WORKFLOW_POLL_SEC)
                continue
            last_bucket = bucket

            active = workflow.active_rows()
            active.sort(
                key=lambda r: (
                    float(r.get("preopen_pct") or 0.0),
                    float(r.get("preopen_vol_ratio") or 0.0),
                    int(r.get("preopen_vol") or 0),
                ),
                reverse=True,
            )
            all_candidates = [r for r in active if r.get("stage") == "CANDIDATE"]
            if all_candidates and candidate_batches_run >= 3:
                for r in all_candidates:
                    workflow.update_stage(str(r.get("symbol") or ""), "MONITOR_10M")
                logger.info(
                    f"Reached 3x4 (12) candidate batches; moved remaining {len(all_candidates)} "
                    "candidates to MONITOR_10M"
                )
                candidates_batch = []
            else:
                candidates_batch = all_candidates[:4]
                if candidates_batch:
                    candidate_batches_run += 1
            monitor_rows = [r for r in active if r.get("stage") == "MONITOR_10M"]
            active = candidates_batch + monitor_rows
            if active:
                logger.info(
                    f"[CYCLE {bucket}] active={len(active)} "
                    f"stages={workflow.counts_by_stage()}"
                )
            for row in active:
                if candle_fetcher.is_in_cooldown():
                    logger.warning(
                        f"Candle cooldown active ({candle_fetcher.cooldown_remaining_sec()}s); "
                        f"deferring remaining workflow checks to next cycle (no candle API calls)."
                    )
                    break
                symbol = str(row.get("symbol") or "")
                token = str(row.get("token") or "")
                stage = str(row.get("stage") or "")
                if stage == "CANDIDATE":
                    # 3m window: 09:15-09:40 (early entry scan).
                    if INDEX_WORKFLOW_EARLY_3M and INDEX_WORKFLOW_3M_WINDOW_START <= now_ist.time() <= INDEX_WORKFLOW_3M_WINDOW_END:
                        bars3, ok3 = update_incremental_candle_cache(
                            symbol, token, "THREE_MINUTE", "3m", 3,
                            date_str, candle_fetcher, logger, now_ist,
                            exchange=str(row.get("exchange") or "NSE"),
                        )
                        if not ok3:
                            bars3 = load_candle_cache(candle_cache_path(symbol, "3m", date_str))
                        result3 = evaluate_3m_entry(bars3 or [], now_ist)
                        if result3.get("sufficient") and result3.get("passed"):
                            entered, why = _workflow_try_entry(
                                ctx, workflow, row, float(result3["price"]),
                                now_ist, "3M", logger,
                            )
                            if entered:
                                logger.info(
                                    f"[3M PASS] {symbol} {result3.get('checks')} "
                                    f"breakout={result3.get('breakout_pct')}% "
                                    f"volx={result3.get('volume_ratio')}"
                                )
                            else:
                                logger.info(f"[3M PASS] {symbol} entry deferred: {why}")
                        elif result3.get("sufficient"):
                            _log_entry_condition_failure(
                                logger, ctx, symbol=symbol, label="3m",
                                result=result3, stage="CANDIDATE", now_ist=now_ist,
                            )
                            logger.info(f"[3M FAIL] {symbol}: {result3.get('reason')} | {result3.get('condition_summary','')}")
                            for line in (result3.get("condition_lines") or []):
                                logger.info("[3M FAIL] %s | %s", symbol, line)
                        continue

                    # 5m check at 09:50+ (once sufficient). On fail -> move to 10m and evaluate immediately.
                    if now_ist.time() < INDEX_WORKFLOW_5M_EVAL_START:
                        continue
                    bars5, ok5 = update_incremental_candle_cache(
                        symbol, token, "FIVE_MINUTE", "5m", 5,
                        date_str, candle_fetcher, logger, now_ist,
                        exchange=str(row.get("exchange") or "NSE"),
                    )
                    if not ok5:
                        bars5 = load_candle_cache(candle_cache_path(symbol, "5m", date_str))
                    result = evaluate_5m_entry(bars5 or [], now_ist)
                    if not result.get("sufficient"):
                        continue
                    if result.get("passed"):
                        entered, why = _workflow_try_entry(
                            ctx, workflow, row, float(result["price"]),
                            now_ist, "5M", logger,
                        )
                        if entered:
                            logger.info(
                                f"[5M PASS] {symbol} {result.get('checks')} "
                                f"breakout={result.get('breakout_pct')}% "
                                f"volx={result.get('volume_ratio')}"
                            )
                        elif why in ("after_entry_cutoff",):
                            logger.info(f"[5M PASS] {symbol} not entered: {why}")
                        else:
                            logger.info(f"[5M PASS] {symbol} entry deferred: {why}")
                    else:
                        workflow.update_stage(symbol, "MONITOR_10M")
                        _log_entry_condition_failure(
                            logger, ctx, symbol=symbol, label="5m",
                            result=result, stage="CANDIDATE->MONITOR_10M", now_ist=now_ist,
                        )
                        logger.info(
                            f"[5M FAIL] {symbol}: {result.get('reason')} | {result.get('condition_summary','')} -> MONITOR_10M"
                        )
                        for line in (result.get("condition_lines") or []):
                            logger.info("[5M FAIL] %s | %s", symbol, line)

                        # Immediately evaluate 10m past/cached candles (no wait for fresh 10m).
                        bars10 = resample_5m_to_10m(bars5 or [])
                        if not bars10:
                            bars10 = load_candle_cache(candle_cache_path(symbol, "10m", date_str)) or []
                        # Only hit 10m API as last resort, never during cooldown.
                        if not bars10 and candle_fetcher is not None and not candle_fetcher.is_in_cooldown():
                            bars10_api, _ok10 = update_incremental_candle_cache(
                                symbol, token, "TEN_MINUTE", "10m", 10,
                                date_str, candle_fetcher, logger, now_ist,
                                exchange=str(row.get("exchange") or "NSE"),
                            )
                            bars10 = bars10_api or load_candle_cache(candle_cache_path(symbol, "10m", date_str)) or []
                        result10 = evaluate_10m_breakout(bars10 or [], now_ist)
                        if result10.get("sufficient") and result10.get("passed"):
                            entered, why = _workflow_try_entry(
                                ctx, workflow, row, float(result10["price"]),
                                now_ist, "10M", logger,
                            )
                            if entered:
                                logger.info(f"[10M PASS] {symbol} immediate (past/cached 10m) {result10.get('checks')}")
                            else:
                                logger.info(f"[10M PASS] {symbol} immediate deferred: {why}")
                        elif result10.get("sufficient"):
                            logger.info(f"[10M FAIL] {symbol}: {result10.get('reason')} (immediate past/cached 10m)")
                        else:
                            logger.info(f"[10M WAIT] {symbol}: {result10.get('reason')} (no fresh wait; used past/cached 10m)")
                elif stage == "MONITOR_10M":
                    bars5, ok5 = update_incremental_candle_cache(
                        symbol, token, "FIVE_MINUTE", "5m", 5,
                        date_str, candle_fetcher, logger, now_ist,
                        exchange=str(row.get("exchange") or "NSE"),
                    )
                    if not ok5:
                        bars5 = load_candle_cache(candle_cache_path(symbol, "5m", date_str))
                    bars = resample_5m_to_10m(bars5 or [])
                    if not bars:
                        bars = load_candle_cache(candle_cache_path(symbol, "10m", date_str)) or []
                    if not bars and candle_fetcher is not None and not candle_fetcher.is_in_cooldown():
                        bars_api, _ok = update_incremental_candle_cache(
                            symbol, token, "TEN_MINUTE", "10m", 10,
                            date_str, candle_fetcher, logger, now_ist,
                            exchange=str(row.get("exchange") or "NSE"),
                        )
                        bars = bars_api or load_candle_cache(candle_cache_path(symbol, "10m", date_str)) or []
                    result = evaluate_10m_breakout(bars or [], now_ist)
                    if not result.get("sufficient"):
                        continue
                    if not result.get("passed"):
                        logger.info(
                            f"[10M FAIL] {symbol}: {result.get('reason')}"
                        )
                        continue
                    if now_ist.time() < dt_time(11, 0):
                        logger.info(
                            f"[10M PASS] {symbol} before 11:00; "
                            f"cutoff/max-position validation still applies"
                        )
                    entered, why = _workflow_try_entry(
                        ctx, workflow, row, float(result["price"]),
                        now_ist, "10M", logger,
                    )
                    if entered:
                        logger.info(
                            f"[10M PASS] {symbol} {result.get('checks')} "
                            f"breakout={result.get('breakout_pct')}% "
                            f"volx={result.get('volume_ratio')}"
                        )
                    else:
                        logger.info(f"[10M PASS] {symbol} entry deferred: {why}")

            time.sleep(INDEX_WORKFLOW_POLL_SEC)
    except KeyboardInterrupt:
        logger.info("Index workflow interrupted by user.")
    finally:
        if dashboard_srv is not None:
            dashboard_srv.shutdown()
        logger.info(
            f"Index workflow summary: stages={workflow.counts_by_stage()} "
            f"entries={len(workflow.entries)} csv={workflow.csv_path}"
        )
        log_session_summary(
            logger,
            state,
            len(workflow.entries),
            {},
            label="INDEX WORKFLOW SUMMARY",
        )
    return 0


# --- Historical replay of the index workflow (simulation) -------------------

SIM_TRADE_CSV_FIELDS = [
    "symbol",
    "index_name",
    "signal",
    "qty",
    "entry_time",
    "entry_price",
    "exit_time",
    "exit_price",
    "exit_reason",
    "gross_pnl",
    "estimated_charges",
    "net_pnl",
    "net_pnl_pct",
    "holding_minutes",
]


def _nse_get_text(
    url: str,
    logger: Optional[logging.Logger] = None,
    timeout: float = 25.0,
    retries: int = 2,
) -> Optional[str]:
    """Download raw text (NSE archive CSVs) with light retry handling."""
    last_err: Optional[Exception] = None
    for attempt in range(1, max(1, retries) + 1):
        try:
            req = urllib.request.Request(url, headers=_NSE_API_HEADERS)
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.read().decode("utf-8", "ignore")
        except urllib.error.HTTPError as exc:
            last_err = exc
            if exc.code == 404:
                break
            if attempt < retries:
                time.sleep(min(5.0, 1.5 * attempt))
        except Exception as exc:  # noqa: BLE001 - network boundary
            last_err = exc
            if attempt < retries:
                time.sleep(min(5.0, 1.5 * attempt))
    if logger is not None:
        logger.warning(
            f"NSE text request failed ({url}): {type(last_err).__name__}: {last_err}"
        )
    return None


def _index_name_key(value: Any) -> str:
    return re.sub(r"[^A-Z0-9]+", "", str(value or "").upper())


def _nse_archive_index_rows(
    date_str: str,
    logger: Optional[logging.Logger] = None,
    cache: Optional[Dict[str, Dict[str, Dict[str, str]]]] = None,
) -> Dict[str, Dict[str, str]]:
    """Download ``ind_close_all_DDMMYYYY.csv`` and key rows by index name."""
    if cache is not None and date_str in cache:
        return cache[date_str]
    try:
        day = datetime.strptime(date_str, "%Y-%m-%d")
    except ValueError:
        return {}
    url = (
        "https://nsearchives.nseindia.com/content/indices/"
        f"ind_close_all_{day.strftime('%d%m%Y')}.csv"
    )
    text = _nse_get_text(url, logger=logger)
    rows: Dict[str, Dict[str, str]] = {}
    if text:
        try:
            for row in csv.DictReader(io.StringIO(text)):
                name = str(row.get("Index Name") or "").strip()
                key = _index_name_key(name)
                if key:
                    rows[key] = row
        except Exception as exc:  # noqa: BLE001
            if logger is not None:
                logger.warning(f"Could not parse NSE index archive {date_str}: {exc}")
    if cache is not None:
        cache[date_str] = rows
    if logger is not None and rows:
        logger.info(f"NSE index archive {date_str}: {len(rows)} indices")
    return rows


def _previous_archive_date(
    date_str: str,
    logger: Optional[logging.Logger] = None,
    cache: Optional[Dict[str, Dict[str, Dict[str, str]]]] = None,
) -> Optional[str]:
    """Return the nearest prior session that has an NSE index archive file."""
    try:
        day = datetime.strptime(date_str, "%Y-%m-%d")
    except ValueError:
        return None
    for delta in range(1, 11):
        candidate = (day - timedelta(days=delta)).strftime("%Y-%m-%d")
        if _nse_archive_index_rows(candidate, logger=logger, cache=cache):
            return candidate
    return None


def _index_metadata_map(
    logger: Optional[logging.Logger] = None,
) -> Dict[str, Dict[str, Any]]:
    """Map normalized index names/symbols to category metadata."""
    rows = fetch_nse_broad_sector_indices(logger=logger)
    if not rows:
        # Fall back to the most recent cached pre-open snapshot; the metadata
        # (name/symbol/category) is stable and does not leak prices into the sim.
        for path in sorted(
            INDEX_WORKFLOW_PREOPEN_CACHE_DIR.glob("preopen_*.json"), reverse=True
        ):
            try:
                data = json.loads(path.read_text(encoding="utf-8"))
                rows = data.get("indices") or []
            except Exception:  # noqa: BLE001
                rows = []
            if rows:
                break
    out: Dict[str, Dict[str, Any]] = {}
    for row in rows or []:
        if not isinstance(row, dict):
            continue
        name = row.get("index") or row.get("index_symbol")
        if name:
            out[_index_name_key(name)] = row
        symbol = row.get("index_symbol")
        if symbol:
            out[_index_name_key(symbol)] = row
    return out


def fetch_index_gap_ranking(
    sim_date: str,
    logger: Optional[logging.Logger] = None,
    archive_cache: Optional[Dict[str, Dict[str, Dict[str, str]]]] = None,
) -> List[Dict[str, Any]]:
    """Rank sector/broad indices by session opening gap (pre-open proxy).

    The NSE pre-open snapshot for a past day is not published, so the replay
    ranks each index by ``open(sim_date) vs close(previous session)`` from the
    official NSE archive CSVs. The opening print is known at 09:15 and the 5m
    entry rule only fires from 09:50, so this introduces no look-ahead.
    """
    cache = archive_cache if archive_cache is not None else {}
    current = _nse_archive_index_rows(sim_date, logger=logger, cache=cache)
    if not current:
        return []
    previous_date = _previous_archive_date(sim_date, logger=logger, cache=cache)
    if not previous_date:
        return []
    previous = _nse_archive_index_rows(previous_date, logger=logger, cache=cache)
    metadata = _index_metadata_map(logger=logger)

    ranked: List[Dict[str, Any]] = []
    for key, row in current.items():
        meta = metadata.get(key)
        prev_row = previous.get(key)
        if not meta or not prev_row:
            continue
        try:
            open_px = float(str(row.get("Open Index Value") or "").replace(",", ""))
            prev_close = float(
                str(prev_row.get("Closing Index Value") or "").replace(",", "")
            )
        except (TypeError, ValueError):
            continue
        if open_px <= 0 or prev_close <= 0:
            continue
        gap_pct = ((open_px - prev_close) / prev_close) * 100.0
        ranked.append(
            {
                "index": str(meta.get("index") or row.get("Index Name") or "").strip(),
                "index_symbol": str(
                    meta.get("index_symbol") or meta.get("index") or ""
                ).strip(),
                "category": str(meta.get("category") or "Index").strip(),
                "pct_change": round(gap_pct, 2),
                "last": round(open_px, 2),
                "previous_close": round(prev_close, 2),
                "open": round(open_px, 2),
                "previous_date": previous_date,
                "timestamp": row.get("Index Date") or sim_date,
            }
        )
    ranked.sort(
        key=lambda item: (
            float(item.get("pct_change") or 0.0),
            float(item.get("open") or 0.0),
        ),
        reverse=True,
    )
    if logger is not None:
        logger.info(
            f"Gap ranking for {sim_date}: {len(ranked)} indices "
            f"(prev session {previous_date}, method=open-vs-prev-close)"
        )
    return ranked


def simulate_workflow_replay(
    sim_date: str,
    top_indices: List[Dict[str, Any]],
    candidates: List[Dict[str, Any]],
    bars_by_symbol: Dict[str, List[Any]],
    logger: logging.Logger,
    slippage_pct: float = 0.0,
    bars3_by_symbol: Optional[Dict[str, List[Any]]] = None,
    early_3m: bool = True,
) -> Dict[str, Any]:
    """Replay 5m entry -> 10m monitoring -> stop/target/EOD on cached bars.

    Pure function: no network, no broker, no email. ``bars_by_symbol`` must
    contain the 5m bars for the simulation date. Optional ``bars3_by_symbol``
    lets early cycles test the 3m fallback while the 5m series is incomplete.
    """
    try:
        day = datetime.strptime(sim_date, "%Y-%m-%d").replace(tzinfo=IST)
    except ValueError:
        return {"trades": [], "stats": {}, "stage_counts": {}}

    slip = max(0.0, float(slippage_pct or 0.0))

    def buy_fill(price: float) -> float:
        value = float(price) * (1.0 + slip / 100.0)
        return round(value, 2)

    def sell_fill(price: float) -> float:
        value = float(price) * (1.0 - slip / 100.0)
        return round(value, 2)

    def at(hh: int, mm: int) -> datetime:
        return day.replace(hour=hh, minute=mm, second=0, microsecond=0)

    cutoff = at(INDEX_WORKFLOW_ENTRY_CUTOFF.hour, INDEX_WORKFLOW_ENTRY_CUTOFF.minute)
    squareoff = at(SQUAREOFF_TIME.hour, SQUAREOFF_TIME.minute)

    index_by_symbol: Dict[str, str] = {}
    stage: Dict[str, str] = {}
    for row in candidates:
        symbol = _normalise_symbol(row.get("symbol"))
        if not symbol or symbol not in bars_by_symbol:
            continue
        index_by_symbol[symbol] = str(row.get("index_name") or "")
        stage[symbol] = "CANDIDATE"

    ten_bars: Dict[str, List[Any]] = {
        symbol: resample_five_to_ten(bars)
        for symbol, bars in bars_by_symbol.items()
        if symbol in stage
    }

    # 5m bars indexed by their close time, which is when a cycle observes them.
    bars_by_close: Dict[str, Dict[datetime, Any]] = {}
    last_close: Dict[str, float] = {}
    timeline: Set[datetime] = set()
    for symbol in stage:
        mapping: Dict[datetime, Any] = {}
        for bar in bars_by_symbol.get(symbol) or []:
            try:
                start = _parse_candle_dt(bar[0])
            except Exception:  # noqa: BLE001
                continue
            close_dt = start + timedelta(minutes=5)
            mapping[close_dt] = bar
            timeline.add(close_dt)
        bars_by_close[symbol] = mapping

    # 3m fallback bars, observed at their own close times.
    bars3_by_close: Dict[str, Dict[datetime, Any]] = {}
    three_timeline: Set[datetime] = set()
    for symbol in stage:
        mapping3: Dict[datetime, Any] = {}
        for bar in (bars3_by_symbol or {}).get(symbol) or []:
            try:
                start = _parse_candle_dt(bar[0])
            except Exception:  # noqa: BLE001
                continue
            close_dt = start + timedelta(minutes=3)
            mapping3[close_dt] = bar
            three_timeline.add(close_dt)
        bars3_by_close[symbol] = mapping3

    positions: Dict[str, Dict[str, Any]] = {}
    trades: List[Dict[str, Any]] = []
    five_evaluated: Set[str] = set()
    five_passed: Set[str] = set()
    five_rejected: Dict[str, str] = {}
    three_evaluated: Set[str] = set()
    three_passed: Set[str] = set()
    three_rejected: Dict[str, str] = {}
    ten_evaluated: Set[str] = set()
    ten_passed: Set[str] = set()
    ten_rejected: Dict[str, str] = {}
    blocked_counts: Dict[str, int] = {"3M": 0, "5M": 0, "10M": 0}
    blocked_reasons: Dict[str, int] = {}
    base_cycle_times = [at(9, 20) + timedelta(minutes=5 * i) for i in range(76)]
    base_cycle_times = [t for t in base_cycle_times if t <= at(15, 25)]
    if timeline:
        base_cycle_times = [t for t in base_cycle_times if t >= min(timeline)]
    cycle_times = sorted(set(base_cycle_times) | three_timeline)

    def committed_margin() -> float:
        exposure = sum(
            float(pos["entry_price"]) * int(pos["qty"])
            for pos in positions.values()
        )
        return round(exposure / max(LEVERAGE, 1.0), 2)

    def close_trade(symbol: str, price: float, when: datetime, reason: str) -> None:
        pos = positions.pop(symbol)
        exit_price = sell_fill(price)
        entry_price = float(pos["entry_price"])
        qty = int(pos["qty"])
        gross = round((exit_price - entry_price) * qty, 2)
        charges = estimate_mis_charges(entry_price, exit_price, qty)
        net = round(gross - charges, 2)
        invested = entry_price * qty
        trades.append(
            {
                "symbol": symbol,
                "index_name": pos["index_name"],
                "signal": pos["signal"],
                "qty": qty,
                "entry_time": pos["entry_time"],
                "entry_iso": pos["entry_iso"],
                "entry_price": round(entry_price, 2),
                "exit_time": when.strftime("%H:%M:%S"),
                "exit_iso": when.isoformat(timespec="seconds"),
                "exit_price": exit_price,
                "exit_reason": reason,
                "gross_pnl": gross,
                "estimated_charges": charges,
                "net_pnl": net,
                "net_pnl_pct": round((net / invested * 100.0), 2) if invested else 0.0,
                "holding_minutes": round(
                    max((when - datetime.fromisoformat(pos["entry_iso"])).total_seconds(), 0.0)
                    / 60.0,
                    1,
                ),
            }
        )
        logger.info(
            f"[SIM EXIT] {symbol} {reason} @ ₹{exit_price:.2f} "
            f"({when.strftime('%H:%M')}) net=₹{net:.2f}"
        )

    def try_open(
        symbol: str, signal: str, price: float, when: datetime
    ) -> Tuple[bool, str]:
        if when.time() > INDEX_WORKFLOW_ENTRY_CUTOFF:
            return False, "after_entry_cutoff"
        if len(positions) >= MAX_CONCURRENT_POSITIONS:
            return False, "max_concurrent_reached"
        if symbol in positions or stage.get(symbol) == "ENTERED":
            return False, "already_open"
        if price <= 0:
            return False, "invalid_price"
        entry_price = buy_fill(price)
        qty, _budget, _exposure = calculate_order_qty(
            None,
            entry_price,
            logger,
            dry_run=True,
            committed_margin=committed_margin(),
        )
        if qty < MIN_AFFORDABLE_SHARES:
            return False, "insufficient_margin"
        stop_loss = round(entry_price * (1.0 - STOP_LOSS_MIN_PCT), 2)
        target_price = round(
            entry_price
            + max(
                MIN_TARGET_PER_SHARE,
                entry_price * STOP_LOSS_MIN_PCT * TARGET_RR_MULTIPLE,
            ),
            2,
        )
        positions[symbol] = {
            "symbol": symbol,
            "index_name": index_by_symbol.get(symbol, ""),
            "signal": signal,
            "qty": int(qty),
            "entry_price": entry_price,
            "entry_time": when.strftime("%H:%M:%S"),
            "entry_iso": when.isoformat(timespec="seconds"),
            "initial_stop": stop_loss,
            "stop": stop_loss,
            "target": target_price,
            "high": entry_price,
            "low": entry_price,
            "breakeven": False,
        }
        stage[symbol] = "ENTERED"
        logger.info(
            f"[SIM ENTRY] {symbol} {signal} @ ₹{entry_price:.2f} "
            f"({when.strftime('%H:%M')}) qty={qty} stop={stop_loss} target={target_price}"
        )
        return True, "entered"

    for when in cycle_times:
        is_five_close = when in timeline
        if is_five_close:
            # Mark prices/close of the just-finished 5m bar.
            for symbol in stage:
                bar = bars_by_close.get(symbol, {}).get(when)
                if bar is not None:
                    last_close[symbol] = float(bar[4])

            # Exits first: stop -> target -> square-off.
            for symbol in list(positions):
                pos = positions[symbol]
                bar = bars_by_close.get(symbol, {}).get(when)
                if bar is not None:
                    open_px, high, low, close_px = (float(bar[i]) for i in (1, 2, 3, 4))
                else:
                    open_px = high = low = close_px = last_close.get(symbol, 0.0)

                stop = float(pos["stop"])
                target = float(pos["target"])
                exit_price: Optional[float] = None
                reason = ""
                if stop > 0 and low <= stop:
                    # Market stop: fill at the stop, or the open if it gapped below.
                    exit_price = min(open_px, stop)
                    reason = "STOP_LOSS_HIT"
                elif target > 0 and high >= target:
                    exit_price = max(open_px, target)
                    reason = "TARGET_HIT"
                elif when >= squareoff:
                    exit_price = close_px
                    reason = "EOD_SQUAREOFF"

                if exit_price is not None:
                    close_trade(symbol, exit_price, when, reason)
                    continue

                pos["high"] = max(float(pos["high"]), high)
                pos["low"] = min(float(pos["low"]), low)
                if BREAKEVEN_AFTER_R > 0 and not pos["breakeven"]:
                    new_stop = compute_breakeven_stop(
                        {
                            "entry_price": pos["entry_price"],
                            "initial_stop_loss": pos["initial_stop"],
                            "stop_loss": pos["stop"],
                            "breakeven_armed": pos["breakeven"],
                            "low_since_entry": pos["low"],
                        },
                        float(pos["high"]),
                        float(pos["low"]),
                    )
                    if new_stop is not None:
                        pos["stop"] = float(new_stop)
                        pos["breakeven"] = True

            if when >= squareoff:
                # Close anything left (e.g. a symbol with no bar at the square-off).
                for symbol in list(positions):
                    close_trade(
                        symbol,
                        last_close.get(symbol, positions[symbol]["entry_price"]),
                        when,
                        "EOD_SQUAREOFF",
                    )
                break

        # Entries: 3m fallback while 5m warms up, then 5m -> 10m monitor queue.
        for symbol in list(stage):
            if symbol in positions:
                continue
            if stage[symbol] == "CANDIDATE":
                result = evaluate_5m_entry(bars_by_symbol.get(symbol) or [], when)
                if result.get("sufficient"):
                    five_evaluated.add(symbol)
                    if result.get("passed"):
                        five_passed.add(symbol)
                        entered, why = try_open(
                            symbol, "5M", float(result.get("price") or 0.0), when
                        )
                        if not entered:
                            blocked_counts["5M"] += 1
                            blocked_reasons[why] = blocked_reasons.get(why, 0) + 1
                    else:
                        five_rejected[symbol] = str(result.get("reason") or "")
                        stage[symbol] = "MONITOR_10M"
                        _log_entry_condition_failure(
                            logger, None, symbol=symbol, label="5m",
                            result=result, stage="SIM_CANDIDATE->MONITOR_10M", now_ist=when,
                        )
                        logger.info(
                            "[SIM 5M FAIL] %s @ %s: %s | %s",
                            symbol, when.strftime("%H:%M"), result.get("reason"),
                            result.get("condition_summary", ""),
                        )
                        for line in (result.get("condition_lines") or []):
                            logger.info("[SIM 5M FAIL] %s | %s", symbol, line)
                elif early_3m and bars3_by_close.get(symbol):
                    result3 = evaluate_3m_entry(
                        (bars3_by_symbol or {}).get(symbol) or [], when
                    )
                    if not result3.get("sufficient"):
                        continue
                    three_evaluated.add(symbol)
                    if result3.get("passed"):
                        three_passed.add(symbol)
                        entered, why = try_open(
                            symbol, "3M", float(result3.get("price") or 0.0), when
                        )
                        if not entered:
                            blocked_counts["3M"] += 1
                            blocked_reasons[why] = blocked_reasons.get(why, 0) + 1
                    else:
                        three_rejected[symbol] = str(result3.get("reason") or "")
                        _log_entry_condition_failure(
                            logger, None, symbol=symbol, label="3m",
                            result=result3, stage="SIM_CANDIDATE", now_ist=when,
                        )
                        logger.info(
                            "[SIM 3M FAIL] %s @ %s: %s | %s",
                            symbol, when.strftime("%H:%M"), result3.get("reason"),
                            result3.get("condition_summary", ""),
                        )
                        for line in (result3.get("condition_lines") or []):
                            logger.info("[SIM 3M FAIL] %s | %s", symbol, line)
            elif stage[symbol] == "MONITOR_10M" and is_five_close:
                result = evaluate_10m_breakout(ten_bars.get(symbol) or [], when)
                if not result.get("sufficient"):
                    continue
                ten_evaluated.add(symbol)
                if result.get("passed"):
                    ten_passed.add(symbol)
                    entered, why = try_open(
                        symbol, "10M", float(result.get("price") or 0.0), when
                    )
                    if not entered:
                        blocked_counts["10M"] += 1
                        blocked_reasons[why] = blocked_reasons.get(why, 0) + 1
                else:
                    ten_rejected[symbol] = str(result.get("reason") or "")

    wins = sum(1 for trade in trades if float(trade["net_pnl"]) > 0)
    losses = sum(1 for trade in trades if float(trade["net_pnl"]) < 0)
    breakeven = len(trades) - wins - losses
    gross = round(sum(float(t["gross_pnl"]) for t in trades), 2)
    charges = round(sum(float(t["estimated_charges"]) for t in trades), 2)
    net = round(sum(float(t["net_pnl"]) for t in trades), 2)
    stage_counts: Dict[str, int] = {}
    for value in stage.values():
        stage_counts[value] = stage_counts.get(value, 0) + 1

    trade_by_symbol = {str(t["symbol"]): t for t in trades}
    symbol_results: List[Dict[str, Any]] = []
    for symbol in sorted(stage):
        trade = trade_by_symbol.get(symbol) or {}
        symbol_results.append(
            {
                "symbol": symbol,
                "index_name": index_by_symbol.get(symbol, ""),
                "final_stage": stage.get(symbol, ""),
                "signal": trade.get("signal", ""),
                "three_min": (
                    "passed"
                    if symbol in three_passed
                    else "rejected"
                    if symbol in three_evaluated
                    else "not_evaluated"
                ),
                "three_min_reason": (
                    "" if symbol in three_passed else three_rejected.get(symbol, "")
                ),
                "five_min": (
                    "passed"
                    if symbol in five_passed
                    else "rejected"
                    if symbol in five_evaluated
                    else "not_evaluated"
                ),
                "five_min_reason": (
                    "" if symbol in five_passed else five_rejected.get(symbol, "")
                ),
                "ten_min": (
                    "passed"
                    if symbol in ten_passed
                    else "rejected"
                    if symbol in ten_evaluated
                    else "not_evaluated"
                ),
                "ten_min_reason": (
                    "" if symbol in ten_passed else ten_rejected.get(symbol, "")
                ),
                "qty": trade.get("qty", ""),
                "entry_time": trade.get("entry_time", ""),
                "entry_price": trade.get("entry_price", ""),
                "exit_time": trade.get("exit_time", ""),
                "exit_price": trade.get("exit_price", ""),
                "exit_reason": trade.get("exit_reason", ""),
                "gross_pnl": trade.get("gross_pnl", ""),
                "net_pnl": trade.get("net_pnl", ""),
            }
        )

    exit_counts: Dict[str, int] = {}
    for trade in trades:
        reason = str(trade.get("exit_reason") or "UNKNOWN")
        exit_counts[reason] = exit_counts.get(reason, 0) + 1

    funnel = {
        "picked": len(stage),
        "three_min": {
            "evaluated": len(three_evaluated),
            "passed": len(three_passed),
            "rejected": len(three_evaluated) - len(three_passed),
            "not_evaluated": len(stage) - len(three_evaluated),
        },
        "five_min": {
            "evaluated": len(five_evaluated),
            "passed": len(five_passed),
            "rejected": len(five_evaluated) - len(five_passed),
            "not_evaluated": len(stage) - len(five_evaluated),
        },
        "ten_min": {
            "evaluated": len(ten_evaluated),
            "passed": len(ten_passed),
            "rejected": len(ten_evaluated) - len(ten_passed),
            "not_evaluated": len(stage) - len(ten_evaluated),
        },
        "entries": {
            "executed": len(trades),
            "blocked": int(sum(blocked_counts.values())),
            "blocked_by_signal": dict(blocked_counts),
            "blocked_reasons": dict(blocked_reasons),
        },
        "exits": exit_counts,
    }

    stats = {
        "date": sim_date,
        "trades": len(trades),
        "wins": wins,
        "losses": losses,
        "breakeven": breakeven,
        "win_rate_pct": round(wins / len(trades) * 100.0, 1) if trades else 0.0,
        "gross_pnl": gross,
        "estimated_charges": charges,
        "net_pnl": net,
        "avg_net_pnl": round(net / len(trades), 2) if trades else 0.0,
        "stage_counts": stage_counts,
    }
    return {
        "date": sim_date,
        "top_indices": top_indices,
        "trades": trades,
        "stats": stats,
        "stage_counts": stage_counts,
        "funnel": funnel,
        "symbol_results": symbol_results,
    }


SIM_SYMBOL_CSV_FIELDS = [
    "symbol",
    "index_name",
    "final_stage",
    "signal",
    "three_min",
    "three_min_reason",
    "five_min",
    "five_min_reason",
    "ten_min",
    "ten_min_reason",
    "qty",
    "entry_time",
    "entry_price",
    "exit_time",
    "exit_price",
    "exit_reason",
    "gross_pnl",
    "net_pnl",
]


def _write_simulation_reports(
    report: Dict[str, Any], logger: logging.Logger
) -> Tuple[Path, Path, Path]:
    INDEX_WORKFLOW_OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    date_str = str(report.get("date") or "unknown")
    json_path = INDEX_WORKFLOW_OUTPUT_DIR / f"mis_sim_index_workflow_{date_str}.json"
    csv_path = INDEX_WORKFLOW_OUTPUT_DIR / f"mis_sim_trades_{date_str}.csv"
    symbols_path = (
        INDEX_WORKFLOW_OUTPUT_DIR / f"mis_sim_symbol_outcomes_{date_str}.csv"
    )

    tmp = json_path.with_suffix(".tmp")
    tmp.write_text(json.dumps(report, indent=2, default=str), encoding="utf-8")
    os.replace(tmp, json_path)

    tmp_csv = csv_path.with_suffix(".tmp")
    with tmp_csv.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(
            handle, fieldnames=SIM_TRADE_CSV_FIELDS, extrasaction="ignore"
        )
        writer.writeheader()
        for trade in report.get("trades") or []:
            writer.writerow({field: trade.get(field, "") for field in SIM_TRADE_CSV_FIELDS})
    os.replace(tmp_csv, csv_path)

    tmp_symbols = symbols_path.with_suffix(".tmp")
    with tmp_symbols.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(
            handle, fieldnames=SIM_SYMBOL_CSV_FIELDS, extrasaction="ignore"
        )
        writer.writeheader()
        for row in report.get("symbol_results") or []:
            writer.writerow({field: row.get(field, "") for field in SIM_SYMBOL_CSV_FIELDS})
    os.replace(tmp_symbols, symbols_path)

    logger.info(f"Simulation report written: {json_path}")
    logger.info(f"Simulation trades CSV written: {csv_path}")
    logger.info(f"Simulation symbol outcomes CSV written: {symbols_path}")
    return json_path, csv_path, symbols_path


def resolve_simulation_date(
    date_arg: Optional[str],
    logger: Optional[logging.Logger] = None,
    archive_cache: Optional[Dict[str, Dict[str, Dict[str, str]]]] = None,
) -> Optional[str]:
    """Resolve YESTERDAY/TODAY/YYYY-MM-DD to a session with archive data."""
    now = datetime.now(IST)
    raw = str(date_arg or "YESTERDAY").strip().upper()
    if raw == "TODAY":
        return now.strftime("%Y-%m-%d")
    if raw == "YESTERDAY":
        day = now.date() - timedelta(days=1)
        for _ in range(10):
            candidate = day.strftime("%Y-%m-%d")
            if _nse_archive_index_rows(candidate, logger=logger, cache=archive_cache):
                return candidate
            day -= timedelta(days=1)
        return None
    try:
        datetime.strptime(raw, "%Y-%m-%d")
    except ValueError:
        if logger is not None:
            logger.error(f"Invalid simulation date: {date_arg!r} (use YYYY-MM-DD)")
        return None
    return raw


def run_index_workflow_simulation(
    date_arg: Optional[str] = "YESTERDAY",
    slippage_pct: Optional[float] = None,
    min_price: Optional[float] = None,
    max_price: Optional[float] = None,
    early_3m: Optional[bool] = None,
) -> int:
    """Replay the index-scaling workflow on a past session (no orders/emails)."""
    logger, log_path = setup_daily_logger("mis_index_sim")
    slip = SIM_SLIPPAGE_PCT if slippage_pct is None else max(0.0, float(slippage_pct))
    lo = INDEX_WORKFLOW_MIN_PRICE if min_price is None else max(0.0, float(min_price))
    hi = INDEX_WORKFLOW_MAX_PRICE if max_price is None else max(0.0, float(max_price))
    if early_3m is None:
        early_3m = INDEX_WORKFLOW_EARLY_3M
    archive_cache: Dict[str, Dict[str, Dict[str, str]]] = {}

    sim_date = resolve_simulation_date(
        date_arg, logger=logger, archive_cache=archive_cache
    )
    if not sim_date:
        logger.error("Could not resolve a simulation date with NSE archive data.")
        return 1
    logger.info(
        f"Index workflow SIMULATION | date={sim_date} | log={log_path} | "
        f"price band ₹{lo:.0f}-{hi:.0f} | slippage={slip}% | "
        f"no orders, no emails"
    )

    preopen_cache_path = INDEX_WORKFLOW_OUTPUT_DIR / f"preopen_{sim_date}.json"
    if preopen_cache_path.exists():
        snapshot = json.loads(preopen_cache_path.read_text(encoding="utf-8"))
        top_indices = rank_top_indices(snapshot.get("indices") or [])
        logger.info(f"Using saved pre-open snapshot: {preopen_cache_path.name}")
        for pos, idx in enumerate(top_indices, start=1):
            logger.info(
                f"  {pos}. {idx.get('index')} {float(idx.get('pct_change') or 0):+.2f}% "
                f"({idx.get('category')})"
            )
        candidates = build_index_candidates(
            top_indices,
            snapshot.get("preopen") or [],
            sim_date,
            logger=logger,
            min_price=lo,
            max_price=hi,
        )
    else:
        ranked = fetch_index_gap_ranking(sim_date, logger=logger, archive_cache=archive_cache)
        if not ranked:
            logger.error(
                f"No index ranking available for {sim_date}; NSE archive may be missing."
            )
            return 1
        top_indices = rank_top_indices(ranked)
        logger.info("Top indices by opening gap (pre-open proxy):")
        for pos, idx in enumerate(top_indices, start=1):
            logger.info(
                f"  {pos}. {idx.get('index')} {float(idx.get('pct_change') or 0):+.2f}% "
                f"(open {idx.get('open')} vs prev close {idx.get('previous_close')})"
            )

        candidates = build_index_candidates(
            top_indices,
            [],
            sim_date,
            logger=logger,
            max_stocks=0,
            # The replay filters by the sim-day 09:15 open price instead, because
            # today's constituent quotes would leak future prices into the past.
            min_price=0.0,
            max_price=0.0,
        )
    if not candidates:
        logger.error("No candidates resolved from the top indices; aborting simulation.")
        return 1

    smart_api, client_code = login_smartapi(logger)
    if smart_api is None or not hasattr(smart_api, "getCandleData"):
        logger.error("Cannot simulate: SmartApi login/SDK unavailable.")
        return 1
    logger.info(f"Simulation login OK (client={client_code})")

    candle_fetcher = PacedCandleFetcher(
        smart_api.getCandleData,
        logger=logger,
        min_interval_sec=CANDLE_MIN_INTERVAL_SEC,
        state_path=LOG_DIR / "candle_rate_limit_state_sim.json",
    )

    from_intraday = f"{sim_date} 09:15"
    to_intraday = f"{sim_date} 15:30"
    bars_by_symbol: Dict[str, List[Any]] = {}
    for pos, row in enumerate(candidates, start=1):
        symbol = str(row.get("symbol") or "")
        token = str(row.get("token") or "")
        if pos == 1 or pos % 10 == 0:
            logger.info(
                f"Fetching {sim_date} 5m candles {pos}/{len(candidates)} ({symbol})..."
            )
        bars = candle_fetcher.fetch(
            {
                "exchange": str(row.get("exchange") or "NSE"),
                "symboltoken": token,
                "interval": "FIVE_MINUTE",
                "fromdate": from_intraday,
                "todate": to_intraday,
            },
            use_cache=False,
        )
        clean = filter_regular_session_candles(bars or [])
        if not clean:
            continue
        clean.sort(key=lambda b: str(b[0]))
        bars_by_symbol[symbol] = clean
        save_candle_cache(
            candle_cache_path(symbol, "5m", sim_date), clean, symbol, "5m", sim_date
        )
        row["ltp"] = round(float(clean[0][1]), 2)
        row["preopen_vol"] = int(float(clean[0][5]))

    # Apply the price band on the sim-day 09:15 open (not today's quote).
    candidates_with_bars = [
        row
        for row in candidates
        if str(row.get("symbol") or "") in bars_by_symbol
    ]
    candidates, price_summary = filter_candidates_by_price(
        candidates_with_bars, min_price=lo, max_price=hi
    )
    kept_symbols = {str(row.get("symbol") or "") for row in candidates}
    bars_by_symbol = {
        symbol: bars for symbol, bars in bars_by_symbol.items() if symbol in kept_symbols
    }
    logger.info(
        f"Price band ₹{price_summary['min_price']:.0f}-"
        f"{price_summary['max_price']:.0f} (09:15 open): "
        f"kept {price_summary['kept']}, dropped "
        f"{price_summary['dropped_below']} below and "
        f"{price_summary['dropped_above']} above, "
        f"{price_summary['unknown_price']} unknown"
    )
    if price_summary["dropped_below_symbols"]:
        logger.info(
            "  below band: "
            + ", ".join(sorted(price_summary["dropped_below_symbols"]))
        )
    if price_summary["dropped_above_symbols"]:
        logger.info(
            "  above band: "
            + ", ".join(sorted(price_summary["dropped_above_symbols"]))
        )

    # Merge positive market-news stocks (negative ignored) into simulation candidates.
    # This mirrors live merge_activity_universe() behavior.
    logger.info("News feeder: fetching positive market-news stocks (negative ignored)...")
    NEWS_FEEDER_MIN_PRICE: float = 100.0
    NEWS_FEEDER_MAX_PRICE: float = 1500.0
    try:
        import scanner as _news_scanner
        _news_rows = _news_scanner.get_positive_market_news_stocks(min_score=7)
        logger.info("News feeder: scanner returned %d positive rows", len(_news_rows or []))
    except Exception as _e:
        _news_rows = []
        logger.warning(f"News scanner unavailable for simulation (skipping): {_e}")
    if _news_rows:
        existing = {_normalise_symbol(r.get("symbol")) for r in candidates}
        added_news = []
        for nr in _news_rows:
            sym = _normalise_symbol(nr.get("raw_ticker") or nr.get("symbol"))
            if not sym or sym in existing:
                continue
            candidates.append({
                "date": sim_date,
                "index_name": "NEWS_POSITIVE",
                "symbol": sym,
                "token": "",
                "ltp": 0.0,
                "preopen_vol": 0,
                "stage": "CANDIDATE",
                "preopen_pct": 0.0,
                "news_score": nr.get("score"),
                "news_catalyst": nr.get("catalyst"),
                "news_company": nr.get("company"),
            })
            existing.add(sym)
            added_news.append(sym)
        if added_news:
            logger.info("News feeder (POSITIVE only, negative ignored): added %d symbols: %s", len(added_news), ", ".join(added_news))
            # resolve tokens for newly added news symbols
            try:
                news_token_map = load_symbol_tokens(added_news, logger=logger)
            except Exception as e:
                news_token_map = {}
                logger.warning(f"News feeder token resolution failed: {e}")
            missing_tokens = []
            for row in candidates:
                sym = _normalise_symbol(row.get("symbol"))
                if sym in news_token_map and not row.get("token"):
                    exch, tok = news_token_map[sym]
                    row["exchange"] = exch
                    row["token"] = tok
            for sym in added_news:
                row = next((r for r in candidates if _normalise_symbol(r.get("symbol")) == sym and str(r.get("index_name")) == "NEWS_POSITIVE"), None)
                if not row or not row.get("token"):
                    missing_tokens.append(sym)
            if missing_tokens:
                logger.warning("News feeder: no token resolved for %d symbols (will be skipped): %s", len(missing_tokens), ", ".join(missing_tokens))
            # fetch 5m candles for added news symbols missing bars
            for pos, row in enumerate([r for r in candidates if str(r.get("index_name")) == "NEWS_POSITIVE"], start=1):
                symbol = str(row.get("symbol") or "")
                token = str(row.get("token") or "")
                if not token or symbol in bars_by_symbol:
                    continue
                bars = candle_fetcher.fetch(
                    {"exchange": str(row.get("exchange") or "NSE"), "symboltoken": token,
                     "interval": "FIVE_MINUTE", "fromdate": from_intraday, "todate": to_intraday},
                    use_cache=False,
                )
                clean = filter_regular_session_candles(bars or [])
                if not clean:
                    logger.info("News feeder: no 5m candles for %s (token=%s)", symbol, token)
                    continue
                clean.sort(key=lambda b: str(b[0]))
                bars_by_symbol[symbol] = clean
                save_candle_cache(candle_cache_path(symbol, "5m", sim_date), clean, symbol, "5m", sim_date)
                row["ltp"] = round(float(clean[0][1]), 2)
                row["preopen_vol"] = int(float(clean[0][5]))
            # apply price band to news rows too (strict 100-1500 for news feeder)
            candidates_with_bars = [row for row in candidates if str(row.get("symbol") or "") in bars_by_symbol]
            news_kept: List[Dict[str, Any]] = []
            dropped_news: List[str] = []
            for row in candidates_with_bars:
                if str(row.get("index_name")) == "NEWS_POSITIVE":
                    p = _as_float(row.get("ltp"))
                    sym = str(row.get("symbol") or "")
                    if p is None or p < NEWS_FEEDER_MIN_PRICE or p > NEWS_FEEDER_MAX_PRICE:
                        dropped_news.append(f"{sym}({p:.1f})" if p is not None else sym)
                        continue
                news_kept.append(row)
            candidates = news_kept
            if dropped_news:
                logger.info(
                    "News feeder price filter %.0f-%.0f dropped %d: %s",
                    NEWS_FEEDER_MIN_PRICE, NEWS_FEEDER_MAX_PRICE, len(dropped_news), ", ".join(dropped_news[:20]),
                )
            kept_symbols = {str(row.get("symbol") or "") for row in candidates}
            bars_by_symbol = {symbol: bars for symbol, bars in bars_by_symbol.items() if symbol in kept_symbols}
            logger.info("After news merge+price filter (100-1500): %d candidates with candles", len(bars_by_symbol))
        else:
            logger.info("News feeder: no new positive symbols to add (already present in candidates or empty after normalization).")
    else:
        logger.info("News feeder: no positive market-news stocks found (or unavailable).")

    logger.info(
        f"Historical candles ready: {len(bars_by_symbol)}/{len(candidates)} symbols"
    )
    if not bars_by_symbol:
        logger.error("No historical candles available; aborting simulation.")
        return 1

    # Early-session 3m fallback data (reuse cache when present).
    bars3_by_symbol: Dict[str, List[Any]] = {}
    if early_3m:
        for pos, row in enumerate(candidates, start=1):
            symbol = str(row.get("symbol") or "")
            token = str(row.get("token") or "")
            path3 = candle_cache_path(symbol, "3m", sim_date)
            cached3 = load_candle_cache(path3)
            if cached3:
                bars3_by_symbol[symbol] = cached3
                continue
            if pos == 1 or pos % 10 == 0:
                logger.info(
                    f"Fetching {sim_date} 3m candles {pos}/{len(candidates)} ({symbol})..."
                )
            fetched3 = candle_fetcher.fetch(
                {
                    "exchange": str(row.get("exchange") or "NSE"),
                    "symboltoken": token,
                    "interval": "THREE_MINUTE",
                    "fromdate": from_intraday,
                    "todate": to_intraday,
                },
                use_cache=False,
            )
            clean3 = filter_regular_session_candles(fetched3 or [])
            if not clean3:
                continue
            clean3.sort(key=lambda b: str(b[0]))
            bars3_by_symbol[symbol] = clean3
            save_candle_cache(path3, clean3, symbol, "3m", sim_date)
        logger.info(
            f"Early 3m candles ready: {len(bars3_by_symbol)}/{len(candidates)} symbols"
        )

    sim_csv_path = INDEX_WORKFLOW_OUTPUT_DIR / f"mis_sim_candidates_{sim_date}.csv"
    write_candidates_csv(sim_csv_path, candidates)
    logger.info(f"Simulation candidate CSV written: {sim_csv_path}")

    report = simulate_workflow_replay(
        sim_date,
        top_indices,
        candidates,
        bars_by_symbol,
        logger,
        slippage_pct=slip,
        bars3_by_symbol=bars3_by_symbol,
        early_3m=early_3m,
    )
    report["ranking_method"] = "open-gap proxy (NSE archive open vs prior close)"
    report["candidates"] = len(candidates)
    report["symbols_with_5m_data"] = len(bars_by_symbol)
    report["symbols_with_3m_data"] = len(bars3_by_symbol)
    report["early_3m_enabled"] = early_3m
    report["slippage_pct"] = slip
    report["price_band"] = price_summary
    report["generated_at"] = datetime.now(IST).isoformat(timespec="seconds")
    report["assumptions"] = [
        "Index ranking uses the session opening gap because historical NSE "
        "pre-open snapshots are not published.",
        "Index constituents come from the current NSE constituent list.",
        "The price band is applied to the sim-day 09:15 open price.",
        "While 5m bars are incomplete, the 3m rule may trigger an early entry; "
        "otherwise the cycle waits for the 5m series.",
        "Entries fill at the signal bar close plus slippage.",
        "Intrabar exits use stop first, then target; stop gaps fill at the open.",
        "10m candles are resampled from the fetched 5m candles.",
        "No broker orders and no emails are sent in simulation.",
    ]
    json_path, trades_csv, symbols_csv = _write_simulation_reports(report, logger)

    stats = report.get("stats") or {}
    trades = report.get("trades") or []
    funnel = report.get("funnel") or {}
    header = (
        f"INDEX WORKFLOW SIMULATION — {sim_date} "
        f"(slippage {slip}% | {len(trades)} trades)"
    )
    logger.info(header)
    for pos, idx in enumerate(top_indices, start=1):
        logger.info(
            f"  {pos}. {idx.get('index')} {float(idx.get('pct_change') or 0):+.2f}%"
        )
    if funnel:
        five = funnel.get("five_min") or {}
        ten = funnel.get("ten_min") or {}
        entries = funnel.get("entries") or {}
        logger.info(
            "FUNNEL | picked={p} | 5m: evaluated={fe} passed={fp} rejected={fr} "
            "| 10m: evaluated={te} passed={tp} rejected={tr} | entries={ee} "
            "blocked={eb} | exits={ex}".format(
                p=funnel.get("picked", 0),
                fe=five.get("evaluated", 0),
                fp=five.get("passed", 0),
                fr=five.get("rejected", 0),
                te=ten.get("evaluated", 0),
                tp=ten.get("passed", 0),
                tr=ten.get("rejected", 0),
                ee=entries.get("executed", 0),
                eb=entries.get("blocked", 0),
                ex=funnel.get("exits", {}),
            )
        )
    if trades:
        logger.info(
            "  #  Symbol     Index                Sig  Entry   Exit    Qty  "
            "Net(₹)   Reason"
        )
        for i, trade in enumerate(trades, start=1):
            logger.info(
                f"  {i:<2} {trade['symbol']:<10} {str(trade['index_name'])[:20]:<20} "
                f"{trade['signal']:<4} {trade['entry_time'][:5]}  "
                f"{trade['exit_time'][:5]}  {trade['qty']:<4} "
                f"{float(trade['net_pnl']):>8.2f} {trade['exit_reason']}"
            )
    else:
        logger.info("  No trades triggered by the workflow rules on this session.")
    logger.info(
        "SUMMARY | trades={trades} wins={wins} losses={losses} breakeven={be} "
        "win_rate={wr}% | gross=₹{gross} charges=₹{charges} net=₹{net} | "
        "stages={stages}".format(
            trades=stats.get("trades", 0),
            wins=stats.get("wins", 0),
            losses=stats.get("losses", 0),
            be=stats.get("breakeven", 0),
            wr=stats.get("win_rate_pct", 0.0),
            gross=stats.get("gross_pnl", 0.0),
            charges=stats.get("estimated_charges", 0.0),
            net=stats.get("net_pnl", 0.0),
            stages=stats.get("stage_counts", {}),
        )
    )
    logger.info(f"Report: {json_path} | Trades CSV: {trades_csv}")
    logger.info(f"Symbol outcomes CSV: {symbols_csv}")
    return 0




def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="AngelOne MIS intraday scanner & browser dashboard")
    parser.add_argument("--host", default=os.getenv("DASHBOARD_HOST", DASHBOARD_HOST))
    parser.add_argument("--port", type=int, default=_env_int("DASHBOARD_PORT", DASHBOARD_PORT))
    parser.add_argument("--exit-after-close", action="store_true")
    parser.add_argument("--live", action="store_true", help="Disable DRY_RUN and place real orders (with --serve: run the index workflow live)")
    parser.add_argument("--squareoff-now", action="store_true", help="Close all open INTRADAY positions immediately and exit")
    parser.add_argument(
        "--simulate",
        nargs="?",
        const="YESTERDAY",
        metavar="YYYY-MM-DD",
        help="Replay the index workflow on a past session (default: yesterday); no orders/emails",
    )
    parser.add_argument(
        "--serve",
        action="store_true",
        help="Run the index workflow with the browser dashboard (use with --live for real orders)",
    )

    parser.add_argument("--improved", action="store_true", help="Enable the opt-in improved profile (default: off)")
    parser.add_argument("--slippage-pct", type=float, default=None, help="Per-side slippage %% applied in --simulate (default: SIM_SLIPPAGE_PCT)")
    parser.add_argument("--test-email", action="store_true", help="Send a test dashboard email and exit")
    parser.add_argument("--email-report-now", action="store_true", help="Send one dashboard report email now and continue/exit as requested")
    parser.add_argument("--index-workflow", action="store_true", help="Alias for --serve (index workflow; add --live for real orders)")
    parser.add_argument("--workflow-now", action="store_true", help="Start the index workflow immediately instead of waiting for the 09:08 pre-open close")
    parser.add_argument("--select-only", action="store_true", help="Only select top-3 indices, write the candidate CSV, email, and exit")
    parser.add_argument("--force-preopen", action="store_true", help="Ignore today's pre-open cache and refetch from NSE")
    parser.add_argument(
        "--min-price",
        type=float,
        default=None,
        help="Workflow candidate lower price bound in ₹ (default: INDEX_WORKFLOW_MIN_PRICE or 100)",
    )
    parser.add_argument(
        "--max-price",
        type=float,
        default=None,
        help="Workflow candidate upper price bound in ₹ (default: INDEX_WORKFLOW_MAX_PRICE or 1500)",
    )
    return parser.parse_args()


def send_test_email(logger: Optional[logging.Logger] = None) -> int:
    """Send a one-off dashboard test email using current local state. No trading."""
    lg = logger or logging.getLogger("mis_email_test")
    if not logger:
        logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
    state = DailyTradeState()
    ctx = RuntimeContext(state=state, logger=lg)
    ctx.mode = "TEST"
    ctx.phase = "TEST_EMAIL"
    ctx.dry_run = DRY_RUN
    reporter = EmailReporter(ctx, logger=lg)
    # Force-enable for explicit test command, but still require credentials.
    reporter.enabled = True
    if not _email_reporting_configured():
        lg.error("[EMAIL] Missing credentials. Set EMAIL_SMTP_USER, EMAIL_SMTP_APP_PASSWORD, EMAIL_TO in .env")
        return 2
    payload = ctx.to_api_payload()
    subject, text_body, html = build_dashboard_report(payload, report_title="Test Email")
    try:
        reporter._send_sync(subject, text_body, html)
        lg.info(f"[EMAIL] Test email sent to {EMAIL_TO}")
        return 0
    except Exception as exc:
        lg.error(f"[EMAIL] Test email failed: {type(exc).__name__}: {exc}")
        return 1


if __name__ == "__main__":
    args = parse_args()
    if args.improved:
        IMPROVED_STRATEGY = True
    if args.test_email:
        raise SystemExit(send_test_email())


    # Simulation: --simulate [date] [--serve]
    # Replay index workflow on a past session (no orders/emails).
    # With --serve, starts dashboard and keeps it running after replay.
    sim_arg = args.simulate
    if sim_arg:
        logger, _ = setup_daily_logger("mis_sim")
        dashboard_srv = None
        ctx = None
        if args.serve:
            ctx = RuntimeContext(state=DailyTradeState(date_str=str(sim_arg)), logger=logger)
            ctx.mode = "SIMULATION"
            ctx.phase = "SIMULATING"
            ctx.dry_run = True
            dashboard_srv = start_dashboard_server(ctx, host=args.host, port=args.port)
            if dashboard_srv is not None:
                logger.info(f"Simulation dashboard running at http://{args.host}:{args.port}")
                print(f"DASHBOARD_URL=http://{args.host}:{args.port}")

        rc = run_index_workflow_simulation(
            date_arg=sim_arg,
            slippage_pct=args.slippage_pct,
            min_price=args.min_price,
            max_price=args.max_price,
        )

        if ctx is not None:
            ctx.phase = "SIMULATION_COMPLETE"
        if args.serve:
            logger.info("Simulation complete. Dashboard still running; press Ctrl+C to exit.")
            try:
                while True:
                    time.sleep(1)
            except KeyboardInterrupt:
                pass
            finally:
                if dashboard_srv is not None:
                    dashboard_srv.shutdown()
        raise SystemExit(rc)

    # Index workflow: --serve (DRY_RUN) or --live --serve (real orders).
    # --index-workflow is kept as a backwards-compatible alias.
    if args.serve or args.index_workflow:
        raise SystemExit(
            run_index_scaling_workflow(
                host=args.host,
                port=args.port,
                live_mode=args.live,
                immediate=args.workflow_now,
                select_only=args.select_only,
                force_preopen=args.force_preopen,
            )
        )

    if args.email_report_now:
        # One-shot report using existing state; no trading side effects.
        _lg, _ = setup_daily_logger("mis_email")
        rc = send_test_email(_lg)  # sends current dashboard snapshot
        if not args.squareoff_now and not args.serve and not args.exit_after_close:
            # If user only asked to send report now, exit.
            # (normal run continues when combined with other flags in future)
            pass
        if os.getenv("EMAIL_REPORT_NOW_EXIT", "true").strip().lower() in ("1","true","yes","on"):
            raise SystemExit(rc)
    run_loop(
        host=args.host,
        port=args.port,
        exit_after_close=args.exit_after_close,
        live_mode=args.live,
        squareoff_now=args.squareoff_now,
    )
