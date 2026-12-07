#!/usr/bin/env python3
"""GIA cloud server - ONE file.

Login, role-based sync, chat + voice/picture storage, Paystack, and Google Drive backup.

PC preview :  pip install flask requests
              python server.py --preview        (prints test logins; keep it running, then run main.py)
Production :  set the environment variables in docs/SERVER_SETUP.md, then
              gunicorn -w 1 --threads 8 -b 0.0.0.0:8000 "server:create_app()"
              (ONE worker on purpose: the database lock and login limiter live in memory.)
Data file  :  GESEMVILLE INTERNATIONAL ACADEMY.db must sit next to this file on first start.
"""
import base64, hashlib, hmac, io, json, logging, os, re, shutil, sqlite3, tempfile, threading, time, uuid
from collections import OrderedDict
from functools import wraps
import requests
from flask import Flask, Response, jsonify, request


# ============================================================================
# server section: tablespec
# ============================================================================
from collections import OrderedDict

# table name -> columns that identify one row
KEYS = OrderedDict([
    # people
    ("students",              ("id",)),
    ("staff",                 ("id",)),
    ("staff_auth_ledger",     ("username",)),
    # school structure
    ("sessions",              ("session_name",)),
    ("classes",               ("class_name",)),
    ("subjects",              ("subject_name",)),
    ("class_subjects",        ("class_name", "subject_name")),
    ("teacher_assignments",   ("teacher_id", "class_name", "subject_name")),
    ("session_enrollments",   ("student_id", "session")),
    # academics
    ("student_scores",        ("student_id", "subject", "term", "session")),
    ("attendance",            ("user_id", "date", "role")),
    # money
    ("fees",                  ("student_id", "session_name", "term")),
    ("student_term_bills",    ("student_id", "term", "session")),
    ("student_fees",          ("student_id", "term", "session")),
    ("payment_history",       ("student_id", "amount_paid", "payment_desc", "payment_date")),
    ("tuition_books_fees",    ("class_name", "term", "session")),
    ("scholarship_students",  ("student_id", "session")),
    ("term_pta_summaries",    ("session_name", "term")),
    ("budget",                ("global_id",)),
    ("petty_cashbook",        ("global_id",)),
    ("inventory_records",     ("student_id", "session")),
    ("inventory_stock_config", ("category",)),
    ("inventory_audit_log",   ("timestamp", "action_type", "details")),
    ("sync_audit_ledger",     ("student_id", "field_altered", "previous_value",
                               "current_value", "timestamp")),
    # communication
    ("announcements",         ("global_id",)),
    ("messages",              ("global_id",)),
    ("portal_notifications",  ("student_id", "title", "created_at")),
    # misc
    ("pictures",              ("entity_type", "entity_id", "name")),
    ("school_settings",       ("setting_key",)),
    ("portal_paystack_payments", ("reference",)),
])

# Binary columns travel as base64 text.
BLOBS = {"pictures": ("image_blob",)}

# Tables that exist only on a phone and are never synchronised.
LOCAL_ONLY = ("current_app_state", "schema_migrations", "system_settings")

# Flag columns the old apps used; the app sets them to 1 after a successful push.
FLAG_COLUMNS = ("sync", "synced")

# Columns that must never be sent to a phone (passwords etc.). The server also
# refuses to overwrite a stored password with an empty value.
SECRET_COLUMNS = {
    "students": ("password",),
    "staff": ("password",),
    "staff_auth_ledger": ("password_hash",),
}

# Server-computed, read-only table delivered to students (class average).
VIRTUAL_TABLES = ("portal_class_stats",)


def key_columns(table):
    return KEYS[table]


def is_synced_table(table):
    return table in KEYS


# ============================================================================
# server section: db
# ============================================================================
import base64
import json
import os
import sqlite3
import threading
import time
import uuid



class RowError(Exception):
    """A single pushed row was rejected (bad data); other rows are unaffected."""


def _jsonable(value):
    if isinstance(value, (bytes, bytearray, memoryview)):
        return {"$b64": base64.b64encode(bytes(value)).decode("ascii")}
    return value


def _from_json(value):
    if isinstance(value, dict) and "$b64" in value:
        return base64.b64decode(value["$b64"])
    return value


def row_to_json(row):
    return {k: _jsonable(row[k]) for k in row.keys()}


def row_from_json(data):
    return {k: _from_json(v) for k, v in data.items()}


def key_json(key):
    return json.dumps(key, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


# A live database from the old desktop/teacher program may lack the tables the cloud features need.
# They are created on start-up (CREATE IF NOT EXISTS: never touches existing data).
EXPECTED_TABLES = [
    """CREATE TABLE IF NOT EXISTS messages (id INTEGER PRIMARY KEY AUTOINCREMENT, global_id TEXT UNIQUE,
       student_id TEXT NOT NULL, staff_key TEXT NOT NULL, sender TEXT NOT NULL, body TEXT NOT NULL,
       created_at TEXT NOT NULL, is_read INTEGER DEFAULT 0, synced INTEGER DEFAULT 0, kind TEXT DEFAULT 'text',
       media_name TEXT, media_secs INTEGER DEFAULT 0, media_status TEXT DEFAULT '')""",
    """CREATE TABLE IF NOT EXISTS announcements (id INTEGER PRIMARY KEY AUTOINCREMENT, global_id TEXT,
       title TEXT DEFAULT '', body TEXT NOT NULL, show_teachers INTEGER DEFAULT 1, show_students INTEGER DEFAULT 1,
       deleted INTEGER DEFAULT 0, updated_at TEXT, synced INTEGER DEFAULT 0)""",
    """CREATE TABLE IF NOT EXISTS portal_notifications (id INTEGER PRIMARY KEY AUTOINCREMENT, student_id TEXT NOT NULL,
       title TEXT NOT NULL, description TEXT DEFAULT '', created_at TEXT NOT NULL, is_read INTEGER DEFAULT 0)""",
    """CREATE TABLE IF NOT EXISTS portal_paystack_payments (reference TEXT PRIMARY KEY, student_id TEXT NOT NULL,
       amount REAL NOT NULL, description TEXT, status TEXT DEFAULT 'PENDING', created_at TEXT, completed_at TEXT,
       applied INTEGER DEFAULT 0, note TEXT)""",
]
EXPECTED_COLUMNS = [
    ("messages", "kind", "TEXT DEFAULT 'text'"), ("messages", "media_name", "TEXT"),
    ("messages", "media_secs", "INTEGER DEFAULT 0"), ("messages", "media_status", "TEXT DEFAULT ''"),
    ("students", "photo_url", "TEXT"), ("staff", "photo_url", "TEXT"),
]


class MasterDB:
    def __init__(self, path):
        self.path = path
        self.lock = threading.RLock()
        self.conn = sqlite3.connect(path, check_same_thread=False, isolation_level=None, timeout=30)
        self.conn.row_factory = sqlite3.Row
        self.conn.execute("PRAGMA journal_mode=WAL")
        self.conn.execute("PRAGMA busy_timeout=30000")
        self._cols = {}
        self.ensure_expected_schema()
        self.ensure_infra()

    # ------------------------------------------------------------------ setup
    def ensure_expected_schema(self):
        with self.lock:
            for sql in EXPECTED_TABLES:
                self.conn.execute(sql)
            for table, col, ddl in EXPECTED_COLUMNS:
                if self.has_table(table) and col not in [r[1] for r in self.conn.execute(f'PRAGMA table_info("{table}")')]:
                    self.conn.execute(f'ALTER TABLE "{table}" ADD COLUMN "{col}" {ddl}')
            self._cols.clear()

    def ensure_infra(self):
        with self.lock:
            self.conn.executescript("""
                CREATE TABLE IF NOT EXISTS gia_changes (
                    rev INTEGER PRIMARY KEY AUTOINCREMENT,
                    tbl TEXT NOT NULL, op TEXT NOT NULL, key TEXT NOT NULL,
                    who TEXT, ts REAL
                );
                CREATE TABLE IF NOT EXISTS gia_meta (k TEXT PRIMARY KEY, v TEXT);
                CREATE TABLE IF NOT EXISTS gia_media (
                    name TEXT PRIMARY KEY, owner TEXT, kind TEXT,
                    size INTEGER, created REAL
                );
            """)
            if self.meta("epoch") is None:
                self.set_meta("epoch", uuid.uuid4().hex)
                self.reindex_all()

    def meta(self, k):
        r = self.conn.execute("SELECT v FROM gia_meta WHERE k=?", (k,)).fetchone()
        return r[0] if r else None

    def set_meta(self, k, v):
        self.conn.execute("INSERT OR REPLACE INTO gia_meta(k,v) VALUES (?,?)", (k, v))

    @property
    def epoch(self):
        return self.meta("epoch")

    def max_rev(self):
        return self.conn.execute("SELECT COALESCE(MAX(rev),0) FROM gia_changes").fetchone()[0]

    def has_table(self, tbl):
        return self.conn.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name=?", (tbl,)).fetchone() is not None

    def columns(self, tbl):
        if tbl not in self._cols:
            self._cols[tbl] = [r[1] for r in self.conn.execute(f'PRAGMA table_info("{tbl}")')]
        return self._cols[tbl]

    def create_sql(self, tbl):
        r = self.conn.execute(
            "SELECT sql FROM sqlite_master WHERE type='table' AND name=?", (tbl,)).fetchone()
        return r[0] if r else None

    def reindex_all(self):
        """Rebuild the change log from the current data and start a new epoch.
        Phones that see a new epoch throw their copy away and download afresh."""
        with self.lock:
            self.conn.execute("BEGIN IMMEDIATE")
            try:
                self.conn.execute("DELETE FROM gia_changes")
                self.conn.execute("DELETE FROM sqlite_sequence WHERE name='gia_changes'")
                now = time.time()
                for tbl, kc in KEYS.items():
                    if not self.has_table(tbl):
                        continue
                    cols = ", ".join(f'"{c}"' for c in kc)
                    rows = self.conn.execute(f'SELECT DISTINCT {cols} FROM "{tbl}"').fetchall()
                    self.conn.executemany(
                        "INSERT INTO gia_changes(tbl,op,key,who,ts) VALUES (?,?,?,?,?)",
                        [(tbl, "put", key_json({c: _jsonable(r[c]) for c in kc}), "seed", now)
                         for r in rows])
                self.set_meta("epoch", uuid.uuid4().hex)
                self.conn.execute("COMMIT")
            except Exception:
                self.conn.execute("ROLLBACK")
                raise

    # ------------------------------------------------------------------- reads
    def _where(self, tbl, key):
        kc = KEYS[tbl]
        return " AND ".join(f'"{c}" IS ?' for c in kc), [key.get(c) for c in kc]

    def fetch(self, tbl, key):
        """Newest row matching the natural key (the fees table holds a few duplicates)."""
        if not self.has_table(tbl):
            return None
        where, params = self._where(tbl, key)
        with self.lock:
            return self.conn.execute(
                f'SELECT * FROM "{tbl}" WHERE {where} ORDER BY rowid DESC LIMIT 1', params).fetchone()

    def changes_after(self, since, limit):
        with self.lock:
            return self.conn.execute(
                "SELECT rev,tbl,op,key FROM gia_changes WHERE rev>? ORDER BY rev LIMIT ?",
                (since, limit)).fetchall()

    # ------------------------------------------------------------------ writes
    def _log(self, tbl, op, key, who):
        self.conn.execute(
            "INSERT INTO gia_changes(tbl,op,key,who,ts) VALUES (?,?,?,?,?)",
            (tbl, op, key_json({c: _jsonable(key.get(c)) for c in KEYS[tbl]}), who, time.time()))

    def put(self, tbl, row, who="", allowed_columns=None, protect_secrets=True):
        """Insert or update one row by natural key. Returns 'inserted'|'updated'|'same'."""
        if tbl not in KEYS:
            raise RowError(f"unknown table {tbl}")
        if not self.has_table(tbl):
            raise RowError(f"table {tbl} missing on server")
        kc = KEYS[tbl]
        key = {c: row.get(c) for c in kc}
        if any(v is None for k, v in key.items() if k not in ("role",)) and tbl != "attendance":
            raise RowError("missing key column")
        cols = self.columns(tbl)
        data = {}
        for c, v in row.items():
            if c not in cols or c == "rowid":
                continue
            if c == "id" and "id" not in kc:
                continue                      # auto-increment ids are local to each database
            if c in FLAG_COLUMNS:
                continue
            if allowed_columns is not None and c not in allowed_columns and c not in kc:
                continue
            data[c] = v
        if protect_secrets:
            for c in ("password", "password_hash"):
                if c in data and (data[c] is None or str(data[c]) == ""):
                    del data[c]
        for c in BLOBS.get(tbl, ()):
            if c in data and isinstance(data[c], str):
                data[c] = base64.b64decode(data[c])
        with self.lock:
            self.conn.execute("BEGIN IMMEDIATE")
            try:
                where, params = self._where(tbl, key)
                cur = self.conn.execute(
                    f'SELECT rowid AS _rid, * FROM "{tbl}" WHERE {where} ORDER BY rowid DESC LIMIT 1', params
                ).fetchone()
                flags = {f: 1 for f in FLAG_COLUMNS if f in cols}
                if cur is None:
                    ins = dict(data)
                    ins.update(flags)
                    names = ", ".join(f'"{c}"' for c in ins)
                    marks = ", ".join("?" for _ in ins)
                    try:
                        self.conn.execute(f'INSERT INTO "{tbl}" ({names}) VALUES ({marks})', list(ins.values()))
                    except sqlite3.IntegrityError as exc:
                        raise RowError(str(exc))
                    status = "inserted"
                else:
                    changed = {c: v for c, v in data.items()
                               if c not in kc and cur[c] != v}
                    if not changed:
                        self.conn.execute("COMMIT")
                        return "same"
                    changed.update(flags)
                    sets = ", ".join(f'"{c}"=?' for c in changed)
                    self.conn.execute(f'UPDATE "{tbl}" SET {sets} WHERE rowid=?',
                                      list(changed.values()) + [cur["_rid"]])
                    status = "updated"
                self._log(tbl, "put", key, who)
                self.conn.execute("COMMIT")
                return status
            except Exception:
                self.conn.execute("ROLLBACK")
                raise

    def log_key(self, tbl, key, who=""):
        """Record that a row was changed by server code that wrote to it directly."""
        with self.lock:
            self._log(tbl, "put", key, who)

    def delete(self, tbl, key, who=""):
        if tbl not in KEYS or not self.has_table(tbl):
            raise RowError(f"unknown table {tbl}")
        where, params = self._where(tbl, key)
        with self.lock:
            self.conn.execute("BEGIN IMMEDIATE")
            try:
                n = self.conn.execute(f'DELETE FROM "{tbl}" WHERE {where}', params).rowcount
                if n:
                    self._log(tbl, "del", key, who)
                self.conn.execute("COMMIT")
                return n
            except Exception:
                self.conn.execute("ROLLBACK")
                raise

    def run(self, sql, params=()):
        with self.lock:
            return self.conn.execute(sql, params)

    def query(self, sql, params=()):
        with self.lock:
            return self.conn.execute(sql, params).fetchall()

    # ------------------------------------------------------------------ backup
    def snapshot_to(self, dest_path):
        """Consistent copy of the database (safe while the server is running)."""
        with self.lock:
            dest = sqlite3.connect(dest_path)
            try:
                self.conn.backup(dest)
            finally:
                dest.close()
        return dest_path

    def close(self):
        with self.lock:
            self.conn.close()


# ============================================================================
# server section: scope
# ============================================================================
ADMIN, TEACHER, STUDENT = "admin", "teacher", "student"

MAX_PHOTO_BYTES = 400_000

_STUDENT_OWN = {  # table -> column holding the student's id
    "student_scores": "student_id", "attendance": "user_id", "fees": "student_id",
    "student_term_bills": "student_id", "student_fees": "student_id",
    "payment_history": "student_id", "scholarship_students": "student_id",
    "session_enrollments": "student_id", "inventory_records": "student_id",
    "portal_notifications": "student_id", "portal_paystack_payments": "student_id",
    "messages": "student_id",
}
_PUBLIC = ("sessions", "classes", "subjects", "class_subjects", "teacher_assignments")
_STAFF_CONTACT_COLS = ("id", "name", "class_assigned", "role", "subjects_assigned", "photo_url")

_TEACHER_READ = (
    "students", "staff", "sessions", "classes", "subjects", "class_subjects",
    "teacher_assignments", "session_enrollments", "student_scores", "attendance",
    "announcements", "messages", "pictures", "school_settings",
)
_TEACHER_CLASS_FINANCE = ("fees", "student_term_bills", "student_fees", "scholarship_students")

TEACHER_WRITE = {
    "student_scores": ("put", "del"), "attendance": ("put", "del"),
    "messages": ("put",), "students": ("put",), "sync_audit_ledger": ("put",),
    "staff": ("put",),
}
STUDENT_WRITE = {"messages": ("put",), "students": ("put",), "portal_notifications": ("put",)}

STUDENT_EDITABLE = ("name", "parent_name", "parent_phone", "gender", "birthday",
                    "date_of_birth", "dob", "photo_url", "password")
TEACHER_SELF_EDITABLE = ("name", "phone", "email", "gender", "photo_url", "password")

_SECRETISH = ("secret", "key", "token", "password")


class Denied(Exception):
    pass


class Scope:
    def __init__(self, role, uid, chat_key="", class_assigned="", staff_role=""):
        self.role = role
        self.uid = str(uid)
        self.chat_key = chat_key
        self.class_assigned = class_assigned or ""
        self.staff_role = (staff_role or "").upper()
        self._class_cache = {}

    @classmethod
    def from_claims(cls, c):
        return cls(c["role"], c["uid"], c.get("chat_key", ""), c.get("cls", ""), c.get("srole", ""))

    # ------------------------------------------------------------------ helpers
    def _student_class(self, db, sid):
        sid = str(sid)
        if sid not in self._class_cache:
            r = db.fetch("students", {"id": sid})
            self._class_cache[sid] = (r["class_name"] if r is not None else None)
        return self._class_cache[sid]

    @staticmethod
    def _safe_setting(row):
        k = str(row["setting_key"] or "").lower()
        return not any(w in k for w in _SECRETISH)

    # -------------------------------------------------------------------- reads
    def can_read_table(self, tbl):
        if tbl not in KEYS:
            return False
        if self.role == ADMIN:
            return True
        if self.role == TEACHER:
            return tbl in _TEACHER_READ or tbl in _TEACHER_CLASS_FINANCE
        return (tbl in _STUDENT_OWN or tbl in _PUBLIC or tbl in
                ("students", "staff", "announcements", "tuition_books_fees", "pictures", "school_settings"))

    def quick_reject(self, tbl, key):
        """Cheap test on the key alone so most invisible changes are skipped fast."""
        if self.role == STUDENT:
            col = _STUDENT_OWN.get(tbl)
            if col and col in key and str(key[col]) != self.uid:
                return True
            if tbl == "students" and str(key.get("id")) != self.uid:
                return True
            if tbl == "pictures" and str(key.get("entity_id")) != self.uid:
                return True
        return False

    def filter_row(self, db, tbl, row):
        """Return the row dict a phone may see, or None."""
        d = {k: row[k] for k in row.keys()}
        for c in SECRET_COLUMNS.get(tbl, ()):
            if c in d:
                d[c] = ""
        if tbl == "staff_auth_ledger" and self.role != ADMIN:
            return None
        if tbl == "school_settings" and not self._safe_setting(row):
            return None
        if tbl == "pictures":
            blob = d.get("image_blob") or b""
            if len(blob) > MAX_PHOTO_BYTES:
                return None
            if self.role == STUDENT and (str(d.get("entity_type", "")).upper() != "STUDENT"
                                         or str(d.get("entity_id")) != self.uid):
                return None
        if self.role == ADMIN:
            if tbl == "messages":      # even admins only see their own chats and the shared office inbox
                return d if d.get("staff_key") in (self.chat_key, "OFFICE") else None
            return d
        if self.role == TEACHER:
            if tbl == "staff" and "salary" in d and str(d["id"]) != self.uid:
                d["salary"] = 0          # colleagues' pay is private
            if tbl == "messages":
                return d if d.get("staff_key") == self.chat_key else None
            if tbl == "announcements":
                return d if (d.get("show_teachers") and not d.get("deleted")) else None
            if tbl in _TEACHER_CLASS_FINANCE:
                if "CLASS TEACHER" not in self.staff_role or not self.class_assigned:
                    return None
                sid = d.get("student_id")
                return d if self._student_class(db, sid) == self.class_assigned else None
            return d if tbl in _TEACHER_READ else None
        # ---- student
        if tbl == "students":
            return d if str(d["id"]) == self.uid else None
        if tbl == "staff":
            return {c: d.get(c) for c in _STAFF_CONTACT_COLS if c in d}
        if tbl == "announcements":
            return d if (d.get("show_students") and not d.get("deleted")) else None
        if tbl == "tuition_books_fees":
            return d if d.get("class_name") == self._student_class(db, self.uid) else None
        col = _STUDENT_OWN.get(tbl)
        if col:
            return d if str(d.get(col)) == self.uid else None
        if tbl in _PUBLIC or tbl in ("pictures", "school_settings"):
            return d
        return None

    # ------------------------------------------------------------------- writes
    def check_write(self, tbl, op):
        if tbl not in KEYS:
            raise Denied("unknown table")
        if self.role == ADMIN:
            return
        table = TEACHER_WRITE if self.role == TEACHER else STUDENT_WRITE
        if op not in table.get(tbl, ()):
            raise Denied(f"{self.role} may not {op} {tbl}")

    def sanitize_put(self, db, tbl, row):
        """Returns (row, allowed_columns|None). Raises Denied."""
        self.check_write(tbl, "put")
        if self.role == ADMIN:
            if tbl == "messages":
                if row.get("staff_key") not in (self.chat_key, "OFFICE"):
                    raise Denied("not your conversation")
                if row.get("sender") == "student":
                    return row, ("is_read",)          # staff may only mark a student's message read
                if row.get("sender") != "staff":
                    raise Denied("bad sender")
            return row, None
        if self.role == STUDENT:
            if tbl == "messages":
                if str(row.get("student_id")) != self.uid or row.get("sender") != "student":
                    raise Denied("students may only send their own messages")
                if not row.get("staff_key") or len(str(row["staff_key"])) > 60:
                    raise Denied("missing recipient")
                if len(str(row.get("body", ""))) > 4000:
                    raise Denied("message too long")
                row = dict(row)
                row.pop("media_status", None)
                return row, None
            if tbl == "students":
                if str(row.get("id")) != self.uid:
                    raise Denied("not your record")
                return row, STUDENT_EDITABLE
            if tbl == "portal_notifications":
                if str(row.get("student_id")) != self.uid:
                    raise Denied("not your notification")
                return row, ("is_read",)
        if self.role == TEACHER:
            if tbl == "messages":
                if row.get("staff_key") != self.chat_key:
                    raise Denied("not your conversation")
                if row.get("sender") == "student":
                    return row, ("is_read",)
                if row.get("sender") != "staff":
                    raise Denied("bad sender")
                return row, None
            if tbl == "staff":
                if str(row.get("id")) != self.uid:
                    raise Denied("staff may only edit their own profile")
                return row, TEACHER_SELF_EDITABLE
            if tbl == "students":
                return row, tuple(c for c in
                                  ("name", "parent_name", "parent_phone", "gender", "class_name",
                                   "photo_url", "birthday", "date_of_birth", "dob"))
        return row, None


# ============================================================================
# server section: auth
# ============================================================================
import base64
import hashlib
import hmac
import json
import re
import time
import threading

TOKEN_DAYS = 30
_SHA256 = re.compile(r"^[0-9a-f]{64}$")


class AuthError(Exception):
    def __init__(self, message, status=401):
        super().__init__(message)
        self.status = status


# ------------------------------------------------------------------ passwords
def hash_password(plain, iterations=200_000):
    salt = hashlib.sha256(str(time.time_ns()).encode()).hexdigest()[:16]
    dk = hashlib.pbkdf2_hmac("sha256", plain.encode(), salt.encode(), iterations).hex()
    return f"pbkdf2${iterations}${salt}${dk}"


def _g(row, key, default=""):
    """Column that may not exist in an older database."""
    return row[key] if key in row.keys() and row[key] is not None else default


def verify_password(stored, supplied):
    """Accepts what the school DB holds today (plain text or SHA-256) and the
    stronger pbkdf2 format, so passwords can be upgraded later without a flag day."""
    stored = "" if stored is None else str(stored)
    supplied = (supplied or "").strip()          # the old apps trimmed what was typed
    if not stored or not supplied:
        return False
    if stored.startswith("pbkdf2$"):
        try:
            _, it, salt, dk = stored.split("$")
            got = hashlib.pbkdf2_hmac("sha256", supplied.encode(), salt.encode(), int(it)).hex()
            return hmac.compare_digest(got, dk)
        except ValueError:
            return False
    if hmac.compare_digest(stored.encode(), supplied.encode()):
        return True
    if _SHA256.match(stored.lower()):
        return hmac.compare_digest(stored.lower(), hashlib.sha256(supplied.encode()).hexdigest())
    return False


# --------------------------------------------------------------------- tokens
def _b64(b):
    return base64.urlsafe_b64encode(b).rstrip(b"=").decode()


def _unb64(s):
    return base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))


def make_token(secret, claims, days=TOKEN_DAYS):
    body = dict(claims)
    body["iat"] = int(time.time())
    body["exp"] = int(time.time()) + days * 86400
    payload = _b64(json.dumps(body, separators=(",", ":")).encode())
    sig = _b64(hmac.new(secret.encode(), payload.encode(), hashlib.sha256).digest())
    return f"{payload}.{sig}"


def read_token(secret, token):
    try:
        payload, sig = token.split(".")
        want = _b64(hmac.new(secret.encode(), payload.encode(), hashlib.sha256).digest())
        if not hmac.compare_digest(sig, want):
            raise AuthError("Invalid session.")
        claims = json.loads(_unb64(payload))
    except (ValueError, TypeError):
        raise AuthError("Invalid session.")
    if claims.get("exp", 0) < time.time():
        raise AuthError("Session expired. Please log in again.")
    return claims


# ----------------------------------------------------------------- rate limit
class Limiter:
    def __init__(self, max_fails=8, window=900):
        self.max_fails, self.window = max_fails, window
        self._fails = {}
        self._lock = threading.Lock()

    def _prune(self, key, now):
        self._fails[key] = [t for t in self._fails.get(key, []) if now - t < self.window]

    def check(self, *keys):
        now = time.time()
        with self._lock:
            for k in keys:
                self._prune(k, now)
                if len(self._fails[k]) >= self.max_fails:
                    raise AuthError("Too many attempts. Try again in a few minutes.", 429)

    def fail(self, *keys):
        now = time.time()
        with self._lock:
            for k in keys:
                self._fails.setdefault(k, []).append(now)

    def clear(self, *keys):
        with self._lock:
            for k in keys:
                self._fails.pop(k, None)


# ---------------------------------------------------------------------- login
def _role_from_staff(role_text):
    return "admin" if "ADMIN" in (role_text or "").upper() else "teacher"


def find_accounts(db, identifier, password):
    """Every account that matches this identifier AND password (normally exactly one)."""
    ident = (identifier or "").strip()
    password = (password or "").strip()
    if not ident or not password:
        return []
    found = []
    for r in db.query("SELECT * FROM staff_auth_ledger WHERE UPPER(username)=UPPER(?)", (ident,)):
        if verify_password(_g(r, "password_hash"), password):
            found.append({"role": "admin", "uid": f"L{r['id']}", "name": r["username"],
                          "chat_key": f"admin:{r['id']}", "cls": "", "srole": _g(r, "clearance_level") or "ADMIN",
                          "source": "ledger", "subjects": "[]"})
    for r in db.query("SELECT * FROM staff WHERE UPPER(COALESCE(email,''))=UPPER(?) OR UPPER(id)=UPPER(?)", (ident, ident)):
        if verify_password(_g(r, "password"), password):
            role = _role_from_staff(_g(r, "role"))
            found.append({"role": role, "uid": str(r["id"]), "name": _g(r, "name") or "User",
                          "chat_key": f"staff:{r['id']}", "cls": _g(r, "class_assigned"),
                          "srole": _g(r, "role") or "STAFF", "source": "staff",
                          "subjects": _g(r, "subjects_assigned") or "[]"})
    for r in db.query("SELECT * FROM students WHERE UPPER(id)=UPPER(?)", (ident,)):
        if verify_password(_g(r, "password"), password):
            found.append({"role": "student", "uid": str(r["id"]), "name": _g(r, "name"),
                          "chat_key": "", "cls": _g(r, "class_name"), "srole": "STUDENT",
                          "source": "student", "subjects": "[]"})
    return found


def account_exists(db, identifier):
    """For the SERVER LOG only (never sent to the phone): does this ID/e-mail exist at all?"""
    ident = (identifier or "").strip()
    return bool(db.query(
        "SELECT 1 FROM staff_auth_ledger WHERE UPPER(username)=UPPER(?) UNION ALL "
        "SELECT 1 FROM staff WHERE UPPER(COALESCE(email,''))=UPPER(?) OR UPPER(id)=UPPER(?) UNION ALL "
        "SELECT 1 FROM students WHERE UPPER(id)=UPPER(?)", (ident, ident, ident, ident)))


# ============================================================================
# server section: finance
# ============================================================================
import re
from datetime import datetime

def table_exists(conn, table_name):
    return conn.execute(
        "SELECT 1 FROM sqlite_master WHERE type='table' AND name=?",
        (table_name,),
    ).fetchone() is not None


def get_columns(conn, table_name):
    if not table_exists(conn, table_name):
        return set()
    return {
        r["name"]
        for r in conn.execute(f'PRAGMA table_info("{table_name}")')
    }


def safe_float(value, default=0.0):
    try:
        return float(value or 0)
    except (ValueError, TypeError):
        return default


def current_timestamp():
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def get_row_value(row, key, default=None):
    if row is None or key not in row.keys():
        return default
    value = row[key]
    return default if value is None else value


def first_existing(columns, candidates):
    for name in candidates:
        if name in columns:
            return name
    return None


class StudentFinanceLedger:
    """
    Read-only, single-student version of SchoolFinanceDashboard's fee logic:

      * fetch_all_student_ledgers   -> ledger()           term-by-term balance carry-forward
      * total_paid_update_sql       -> total_paid()       THE one total_paid formula (SELECT only)
      * calculate_books_and_tuition -> books_and_tuition() books first, then tuition
      * scholarship_students        -> is_scholarship()

    Nothing here writes to the database. Payments, discounts, old-debt edits,
    rollovers and fee setup stay in the school's admin app.

    fees.total_bal_due is the TERM BILL (not the outstanding balance):
        TERM 1 balance = (bal_bf + bill) - (p1+p2+p3 + bf_to_bill - bf_from_slots)
        TERM 2 balance = (TERM 1 balance + bill) - (p1+p2+p3)
        TERM 3 balance = (TERM 2 balance + bill) - (p1+p2+p3)
    """

    TERMS = ("TERM 1", "TERM 2", "TERM 3")

    def __init__(self, conn):
        self.conn = conn

    # ---------- normalising ----------

    @staticmethod
    def normalize_session(session):
        return str(session or "").replace("-", "/").strip()

    @staticmethod
    def normalize_term(term):
        return str(term or "").strip().upper()

    # ---------- small lookups ----------

    def is_scholarship(self, student_id):
        if not table_exists(self.conn, "scholarship_students"):
            return False
        return self.conn.execute(
            "SELECT 1 FROM scholarship_students WHERE CAST(student_id AS TEXT) = ?",
            (str(student_id),),
        ).fetchone() is not None

    def latest_period(self, student_id):
        """(session, term) of the student's newest fee row - used only when
        the school's sessions table gives no current session/term."""
        cols = get_columns(self.conn, "fees")
        if not {"student_id", "session_name", "term"} <= cols:
            return "", ""
        order = "id" if "id" in cols else "rowid"
        row = self.conn.execute(
            "SELECT session_name, term FROM fees "
            f"WHERE CAST(student_id AS TEXT) = ? ORDER BY {order} DESC LIMIT 1",
            (str(student_id),),
        ).fetchone()
        return (row["session_name"], row["term"]) if row else ("", "")

    def term_rows(self, student_id, session):
        """{TERM: fee row}. If a term has duplicate rows, the newest wins
        (same as the dashboard, where the last row read replaces the earlier)."""
        cols = get_columns(self.conn, "fees")
        if not {"student_id", "session_name", "term"} <= cols:
            return {}
        slash = self.normalize_session(session)
        order = "id" if "id" in cols else "rowid"
        rows = self.conn.execute(
            "SELECT * FROM fees WHERE CAST(student_id AS TEXT) = ? "
            f"AND session_name IN (?, ?) ORDER BY {order}",
            (str(student_id), slash, slash.replace("/", "-")),
        ).fetchall()
        return {self.normalize_term(r["term"]): r for r in rows}

    # ---------- THE one total_paid formula (SELECT version) ----------

    def total_paid(self, student_id):
        """
        total_paid = (P1+P2+P3 of every term) + B/F paid - B/F taken from slots
                     + old-B/F payments that belong to the term bill
        Duplicate rows for the same student/session/term/class count once (MAX).
        Same formula as total_paid_update_sql(); this one only reads.
        """
        cols = get_columns(self.conn, "fees")
        if not {"student_id", "session_name", "term"} <= cols:
            return 0.0

        def mx(name):
            return f"MAX(COALESCE({name}, 0))" if name in cols else "0"

        slots = " + ".join(
            f"COALESCE({c}, 0)" for c in ("p1", "p2", "p3") if c in cols
        ) or "0"
        class_expr = 'COALESCE("class", \'\')' if "class" in cols else "''"

        row = self.conn.execute(
            f"""
            WITH term_totals AS (
                SELECT session_name, term, {class_expr} AS class_name,
                       MAX({slots}) + {mx('bf_paid')}
                       - {mx('bf_from_slots')} + {mx('bf_to_bill')} AS term_paid
                FROM fees
                WHERE CAST(student_id AS TEXT) = ?
                GROUP BY session_name, term, {class_expr}
            )
            SELECT COALESCE(SUM(term_paid), 0) AS total FROM term_totals
            """,
            (str(student_id),),
        ).fetchone()
        return safe_float(row["total"])

    # ---------- the ledger for one term ----------

    def ledger(self, student_id, session, term):
        session = self.normalize_session(session)
        term = self.normalize_term(term)

        out = {
            "session": session, "term": term,
            "has_record": False, "scholarship": False,
            "bal_bf": 0.0, "bf_paid": 0.0, "bill": 0.0,
            "total_due": 0.0, "paid": 0.0, "balance": 0.0,
            "p1": 0.0, "p2": 0.0, "p3": 0.0,
            "total_paid": self.total_paid(student_id),
            "class_name": "", "status": "NO RECORD",
        }

        rows = self.term_rows(student_id, session)
        active = rows.get(term)
        out["has_record"] = active is not None

        if self.is_scholarship(student_id):
            out.update(scholarship=True, status="SCHOLARSHIP")
            return out

        def num(row, key):
            return safe_float(get_row_value(row, key)) if row is not None else 0.0

        def slots(row):
            return num(row, "p1") + num(row, "p2") + num(row, "p3")

        t1, t2, t3 = (rows.get(t) for t in self.TERMS)

        # Missing earlier terms count as zero (nothing is invented).
        t1_bbf, t1_bill = num(t1, "bal_bf"), num(t1, "total_bal_due")
        t1_paid = slots(t1) + num(t1, "bf_to_bill") - num(t1, "bf_from_slots")
        t1_deficit = (t1_bbf + t1_bill) - t1_paid

        t2_bbf, t2_bill, t2_paid = t1_deficit, num(t2, "total_bal_due"), slots(t2)
        t2_deficit = (t2_bbf + t2_bill) - t2_paid

        t3_bbf, t3_bill, t3_paid = t2_deficit, num(t3, "total_bal_due"), slots(t3)
        t3_deficit = (t3_bbf + t3_bill) - t3_paid

        if term == "TERM 1":
            bbf, bill, net = t1_bbf, t1_bill, t1_deficit
            bf_paid = num(t1, "bf_paid")
            collected = t1_paid + bf_paid
        elif term == "TERM 2":
            bbf, bill, net = t2_bbf, t2_bill, t2_deficit
            bf_paid, collected = 0.0, t2_paid
        elif term == "TERM 3":
            bbf, bill, net = t3_bbf, t3_bill, t3_deficit
            bf_paid, collected = 0.0, t3_paid
        else:
            return out

        class_name = (
            get_row_value(active, "class") if active is not None else ""
        ) or ""

        out.update(
            bal_bf=bbf, bf_paid=bf_paid, bill=bill,
            total_due=bbf + bf_paid + bill,   # original B/F + bill, before B/F payments
            paid=collected, balance=net,
            p1=num(active, "p1"), p2=num(active, "p2"), p3=num(active, "p3"),
            class_name=class_name,
            status=("CLEARED" if net <= 0 else "OWING") if out["has_record"]
            else "NO RECORD",
        )
        return out

    # ---------- books first, then tuition ----------

    def books_and_tuition(self, class_name, session, term, total_paid, student_id):
        """Same rule as the dashboard: BOOKS FIRST, then TUITION. Money that
        cleared a registered old debt is not counted. Each part is credited
        once fully covered (as the dashboard does)."""
        if not class_name or not table_exists(self.conn, "tuition_books_fees"):
            return None
        session = self.normalize_session(session)
        term = self.normalize_term(term)

        cfg = self.conn.execute(
            "SELECT books_cost, tuition_fee FROM tuition_books_fees "
            "WHERE class_name = ? AND session = ? AND term = ? LIMIT 1",
            (class_name, session, term),
        ).fetchone()
        if not cfg:
            return None

        old_debt_paid = 0.0
        fee_cols = get_columns(self.conn, "fees")
        if {"bf_paid", "old_debt_set"} <= fee_cols:
            row = self.conn.execute(
                "SELECT COALESCE(MAX(bf_paid), 0) AS v FROM fees "
                "WHERE CAST(student_id AS TEXT) = ? AND session_name IN (?, ?) "
                "AND COALESCE(old_debt_set, 0) = 1",
                (str(student_id), session, session.replace("/", "-")),
            ).fetchone()
            old_debt_paid = safe_float(row["v"])

        books = safe_float(cfg["books_cost"])
        tuition = safe_float(cfg["tuition_fee"])
        pool = max(0.0, safe_float(total_paid) - old_debt_paid)

        books_paid = tuition_paid = remaining = 0.0
        if pool >= books:
            remaining = pool - books
            books_paid = books
        if remaining >= tuition:
            remaining -= tuition
            tuition_paid = tuition

        return {
            "books_cost": books, "books_paid": books_paid,
            "tuition_fee": tuition, "tuition_paid": tuition_paid,
            "overpayment": remaining,
        }


# ============================================================
# FEES / PAYMENTS (read-only)
# ============================================================


def apply_successful_payment(conn, ledger, reference, paid_amount, session, term):
    """
    Record a VERIFIED Paystack payment. Safe to call twice for the same
    reference: only the first call writes anything (returns None the second time).

      * payment_history  <- always (status COMPLETED, synced = 0)
      * fees.p1/p2/p3    <- only for "School Fee": the first empty payment slot
                            of the current term takes the amount, so the balance
                            on the Payments page drops. Other descriptions
                            (uniform, books ...) are logged in payment_history only.
    """
    row = conn.execute(
        "SELECT * FROM portal_paystack_payments WHERE reference = ?", (reference,)
    ).fetchone()
    if row is None:
        return None

    now = current_timestamp()
    sid = str(row["student_id"])
    description = row["description"] or "School Fee"
    slot = None

    with conn:   # one transaction: all of it, or none of it
        claimed = conn.execute(
            "UPDATE portal_paystack_payments SET status = 'SUCCESS', completed_at = ? "
            "WHERE reference = ? AND status <> 'SUCCESS'",
            (now, reference),
        ).rowcount
        if not claimed:
            return None

        if table_exists(conn, "payment_history"):
            conn.execute(
                "INSERT INTO payment_history "
                "(student_id, amount_paid, payment_desc, status, payment_date, synced) "
                "VALUES (?, ?, ?, 'COMPLETED', ?, 0)",
                (sid, paid_amount,
                 f"Paystack online payment - {description} (ref {reference})", now),
            )

        if description == "School Fee" and table_exists(conn, "fees") and session and term:
            fee_row = ledger.term_rows(sid, session).get(ledger.normalize_term(term))
            if fee_row is not None:
                for name in ("p1", "p2", "p3"):
                    if name in fee_row.keys() and safe_float(fee_row[name]) == 0:
                        conn.execute(
                            f"UPDATE fees SET {name} = ?, synced = 0 WHERE id = ?",
                            (paid_amount, fee_row["id"]),
                        )
                        slot = name
                        break

        conn.execute(
            "UPDATE portal_paystack_payments SET applied = ?, note = ? WHERE reference = ?",
            (1 if slot else 0,
             f"applied to {slot}" if slot else "logged in payment history only",
             reference),
        )

    return {"amount": paid_amount, "reference": reference,
            "description": description, "slot": slot, "date": now}


# ============================================================================
# server section: payments
# ============================================================================
import hashlib
import hmac
import json
import re
import time
import uuid

import requests


MAX_KOBO = 100_000_000          # N1,000,000 ceiling for one payment
MIN_KOBO = 10_000               # N100
DESCRIPTIONS = ("School Fee", "Uniform", "Books", "Cardigan", "Sports Wear", "Donation")


class PayError(Exception):
    def __init__(self, message, status=400):
        super().__init__(message)
        self.status = status


class PaystackAPI:
    BASE = "https://api.paystack.co"

    def __init__(self, secret):
        self.secret = secret

    def _h(self):
        return {"Authorization": f"Bearer {self.secret}", "Content-Type": "application/json"}

    def initialize(self, email, amount_kobo, reference, callback_url="", metadata=None):
        payload = {"email": email, "amount": int(amount_kobo), "currency": "NGN",
                   "reference": reference, "metadata": metadata or {}}
        if callback_url:
            payload["callback_url"] = callback_url
        try:
            data = requests.post(f"{self.BASE}/transaction/initialize", json=payload,
                                 headers=self._h(), timeout=20).json()
        except Exception:
            raise PayError("Could not reach Paystack. Try again.", 502)
        url = (data.get("data") or {}).get("authorization_url")
        if data.get("status") and url:
            return url
        raise PayError(data.get("message") or "Paystack refused the request.")

    def verify(self, reference):
        """-> (state, amount_kobo); state is success|failed|pending."""
        try:
            data = requests.get(f"{self.BASE}/transaction/verify/{reference}",
                                headers=self._h(), timeout=20).json()
        except Exception:
            raise PayError("Could not reach Paystack.", 502)
        if not data.get("status"):
            return "pending", 0
        info = data.get("data") or {}
        status = str(info.get("status", "")).lower()
        state = "success" if status == "success" else "failed" if status in ("failed", "reversed") else "pending"
        return state, int(info.get("amount") or 0)


def webhook_signature_ok(secret, raw_body, header):
    if not secret or not header:
        return False
    want = hmac.new(secret.encode(), raw_body, hashlib.sha512).hexdigest()
    return hmac.compare_digest(want, header.strip())


def new_reference(student_id):
    safe = re.sub(r"[^A-Za-z0-9]", "", str(student_id))[:12]
    return f"GIA-{safe}-{int(time.time())}-{uuid.uuid4().hex[:6]}"


def payer_email(student_id, domain):
    return f"{re.sub(r'[^A-Za-z0-9]', '', str(student_id)).lower() or 'student'}@{domain}"


def current_period(db):
    r = db.query("SELECT session_name, current_term FROM sessions ORDER BY rowid DESC LIMIT 1")
    return (r[0]["session_name"], r[0]["current_term"]) if r else ("", "")


def start_payment(db, api, student, amount_naira, description, email_domain, callback_url):
    try:
        amount = round(float(amount_naira), 2)
    except (TypeError, ValueError):
        raise PayError("Enter a valid amount.")
    kobo = int(round(amount * 100))
    if not (MIN_KOBO <= kobo <= MAX_KOBO):
        raise PayError("Amount must be between N100 and N1,000,000.")
    if description not in DESCRIPTIONS:
        raise PayError("Unknown payment type.")
    ref = new_reference(student["uid"])
    url = api.initialize(payer_email(student["uid"], email_domain), kobo, ref, callback_url,
                         {"student_id": student["uid"], "description": description,
                          "student_name": student.get("name", "")})
    db.run("INSERT INTO portal_paystack_payments (reference, student_id, amount, description, status, created_at) "
           "VALUES (?,?,?,?, 'PENDING', ?)", (ref, student["uid"], amount, description, current_timestamp()))
    db.log_key("portal_paystack_payments", {"reference": ref}, "paystack")
    return {"authorization_url": url, "reference": ref}


def settle(db, reference, state, paid_kobo):
    """Apply a Paystack result to the books. Idempotent. Returns a result dict."""
    rows = db.query("SELECT * FROM portal_paystack_payments WHERE reference=?", (reference,))
    if not rows:
        return {"state": "unknown"}
    row = rows[0]
    if str(row["status"]).upper() == "SUCCESS":
        return {"state": "success", "amount_kobo": int(round(safe_float(row["amount"]) * 100)), "already": True}
    if state == "failed":
        db.run("UPDATE portal_paystack_payments SET status='FAILED' WHERE reference=? AND status<>'SUCCESS'", (reference,))
        db.log_key("portal_paystack_payments", {"reference": reference}, "paystack")
        return {"state": "failed"}
    if state != "success":
        return {"state": "pending"}
    expected = int(round(safe_float(row["amount"]) * 100))
    if paid_kobo != expected:
        db.run("UPDATE portal_paystack_payments SET status='MISMATCH', note=? WHERE reference=?",
               (f"paid {paid_kobo} kobo, expected {expected}", reference))
        db.log_key("portal_paystack_payments", {"reference": reference}, "paystack")
        return {"state": "mismatch"}

    session, term = current_period(db)
    sid = str(row["student_id"])
    with db.lock:
        db.conn.execute("BEGIN IMMEDIATE")
        try:
            ledger = StudentFinanceLedger(db.conn)
            res = apply_successful_payment(db.conn, ledger, reference, paid_kobo / 100.0, session, term)
            if db.conn.in_transaction:
                db.conn.execute("COMMIT")
        except Exception:
            if db.conn.in_transaction:
                db.conn.execute("ROLLBACK")
            raise
    if res is None:
        return {"state": "success", "amount_kobo": paid_kobo, "already": True}

    db.log_key("portal_paystack_payments", {"reference": reference}, "paystack")
    ph = db.query("SELECT * FROM payment_history WHERE student_id=? AND payment_desc LIKE ? ORDER BY rowid DESC LIMIT 1",
                  (sid, f"%ref {reference}%"))
    if ph:
        db.log_key("payment_history", {c: ph[0][c] for c in
                                        ("student_id", "amount_paid", "payment_desc", "payment_date")}, "paystack")
    if res.get("slot"):
        fee = StudentFinanceLedger(db.conn).term_rows(sid, session).get(
            StudentFinanceLedger.normalize_term(term))
        if fee is not None:
            db.log_key("fees", {"student_id": fee["student_id"], "session_name": fee["session_name"],
                                "term": fee["term"]}, "paystack")
    try:
        db.put("portal_notifications", {
            "student_id": sid, "title": "Payment received",
            "description": f"N{paid_kobo / 100:,.2f} for {row['description']} (ref {reference}).",
            "created_at": current_timestamp(), "is_read": 0}, "paystack")
    except Exception:
        pass
    return {"state": "success", "amount_kobo": paid_kobo, "slot": res.get("slot")}


# ============================================================================
# server section: drive
# ============================================================================
import io
import json
import logging
import os
import shutil
import tempfile
import threading
import time

drive_log = logging.getLogger("gia.drive")
SCOPES = ["https://www.googleapis.com/auth/drive.file"]
SQLITE_MIME = "application/x-sqlite3"


class DriveBackend:
    """Interface: find/upload/download one named file."""

    def upload(self, name, path):
        raise NotImplementedError

    def download(self, name, dest_path):
        """Returns True if a file was downloaded."""
        raise NotImplementedError


class FolderBackend(DriveBackend):
    """Plain folder (e.g. a mounted Drive/rclone folder) - also used by the tests."""

    def __init__(self, folder):
        self.folder = folder
        os.makedirs(folder, exist_ok=True)

    def upload(self, name, path):
        tmp = os.path.join(self.folder, name + ".part")
        shutil.copyfile(path, tmp)
        os.replace(tmp, os.path.join(self.folder, name))

    def download(self, name, dest_path):
        src = os.path.join(self.folder, name)
        if not os.path.exists(src):
            return False
        shutil.copyfile(src, dest_path)
        return True


class GoogleDriveBackend(DriveBackend):
    def __init__(self, env=None):
        env = env or os.environ
        self.auth = env.get("GDRIVE_AUTH", "oauth").lower()
        self.folder_id = env.get("GDRIVE_FOLDER_ID", "").strip()
        self.env = env
        self._service = None
        self._lock = threading.Lock()

    def _credentials(self):
        if self.auth == "service_account":
            from google.oauth2 import service_account
            raw = self.env.get("GDRIVE_SERVICE_ACCOUNT_JSON", "")
            info = json.loads(raw) if raw.strip().startswith("{") else json.load(open(raw))
            return service_account.Credentials.from_service_account_info(info, scopes=SCOPES)
        from google.oauth2.credentials import Credentials
        return Credentials(
            token=None,
            refresh_token=self.env["GDRIVE_REFRESH_TOKEN"],
            token_uri="https://oauth2.googleapis.com/token",
            client_id=self.env["GDRIVE_CLIENT_ID"],
            client_secret=self.env["GDRIVE_CLIENT_SECRET"],
            scopes=SCOPES,
        )

    def service(self):
        with self._lock:
            if self._service is None:
                from googleapiclient.discovery import build
                self._service = build("drive", "v3", credentials=self._credentials(),
                                      cache_discovery=False)
            return self._service

    def _find(self, name):
        q = f"name='{name.replace(chr(39), chr(92) + chr(39))}' and trashed=false"
        if self.folder_id:
            q += f" and '{self.folder_id}' in parents"
        res = self.service().files().list(
            q=q, fields="files(id,name,modifiedTime)", orderBy="modifiedTime desc",
            supportsAllDrives=True, includeItemsFromAllDrives=True).execute()
        files = res.get("files", [])
        return files[0] if files else None

    def upload(self, name, path):
        from googleapiclient.http import MediaFileUpload
        media = MediaFileUpload(path, mimetype=SQLITE_MIME, resumable=True, chunksize=1024 * 1024)
        existing = self._find(name)
        if existing:
            self.service().files().update(fileId=existing["id"], media_body=media,
                                          supportsAllDrives=True).execute()
        else:
            body = {"name": name}
            if self.folder_id:
                body["parents"] = [self.folder_id]
            self.service().files().create(body=body, media_body=media, fields="id",
                                          supportsAllDrives=True).execute()

    def download(self, name, dest_path):
        from googleapiclient.http import MediaIoBaseDownload
        existing = self._find(name)
        if not existing:
            return False
        req = self.service().files().get_media(fileId=existing["id"], supportsAllDrives=True)
        with io.FileIO(dest_path, "wb") as fh:
            dl = MediaIoBaseDownload(fh, req, chunksize=1024 * 1024)
            done = False
            while not done:
                _, done = dl.next_chunk()
        return True


def backend_from_env(env=None):
    env = env or os.environ
    if env.get("GDRIVE_LOCAL_FOLDER"):
        return FolderBackend(env["GDRIVE_LOCAL_FOLDER"])
    if env.get("GDRIVE_REFRESH_TOKEN") or env.get("GDRIVE_SERVICE_ACCOUNT_JSON"):
        return GoogleDriveBackend(env)
    return None


def restore_if_missing(backend, name, db_path):
    """Call BEFORE opening the database. Returns 'kept'|'restored'|'none'."""
    if os.path.exists(db_path) and os.path.getsize(db_path) > 0:
        return "kept"
    if backend is None:
        return "none"
    tmp = db_path + ".restore"
    try:
        if backend.download(name, tmp):
            os.replace(tmp, db_path)
            return "restored"
    except Exception:
        drive_log.exception("Drive restore failed")
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
    return "none"


class DriveMirror:
    """Uploads a snapshot when the database has changed, at most every `interval` seconds."""

    def __init__(self, db, backend, name, interval=300):
        self.db, self.backend, self.name, self.interval = db, backend, name, interval
        self._last_rev = None
        self._stop = threading.Event()
        self.last_ok = None
        self.last_error = ""

    def sync_now(self, force=False):
        if self.backend is None:
            return False
        rev = (self.db.max_rev(), self.db.epoch)
        if not force and rev == self._last_rev:
            return False
        fd, tmp = tempfile.mkstemp(suffix=".db")
        os.close(fd)
        try:
            self.db.snapshot_to(tmp)
            self.backend.upload(self.name, tmp)
            self._last_rev = rev
            self.last_ok, self.last_error = time.time(), ""
            drive_log.info("Drive backup uploaded (%s)", self.name)
            return True
        except Exception as exc:                  # never crash the server over a backup
            self.last_error = f"{type(exc).__name__}: {exc}"
            drive_log.exception("Drive backup failed")
            return False
        finally:
            if os.path.exists(tmp):
                os.remove(tmp)

    def start(self):
        if self.backend is None:
            drive_log.warning("No Drive credentials configured: running WITHOUT cloud backup.")
            return
        threading.Thread(target=self._loop, daemon=True, name="drive-mirror").start()

    def _loop(self):
        while not self._stop.wait(self.interval):
            self.sync_now()

    def stop(self):
        self._stop.set()


# ============================================================================
# server section: app
# ============================================================================
import json
import logging
import os
import re
import shutil
import time
from functools import wraps

from flask import Flask, Response, jsonify, request


log = logging.getLogger("gia")

MEDIA_RE = re.compile(r"^[0-9a-f]{32}\.(jpg|jpeg|png|3gp|m4a|aac|mp3|wav|ogg|amr)$")
IMAGE_EXT = {"jpg", "jpeg", "png"}
MAX_BYTES = {"image": 8 * 1024 * 1024, "voice": 3 * 1024 * 1024}
MAX_PUSH = 500


class Config:
    def __init__(self, env=None):
        e = env if env is not None else os.environ
        self.secret = e.get("GIA_SECRET", "")
        self.data_dir = e.get("GIA_DATA_DIR", os.path.join(os.getcwd(), "data"))
        self.db_name = e.get("GIA_DB_NAME", "GESEMVILLE INTERNATIONAL ACADEMY.db")
        self.seed_db = e.get("GIA_SEED_DB", os.path.join(os.path.dirname(os.path.abspath(__file__)), self.db_name))
        self.paystack_secret = e.get("PAYSTACK_SECRET_KEY", "")
        self.public_base_url = e.get("PUBLIC_BASE_URL", "").rstrip("/")
        self.email_domain = e.get("PAYSTACK_EMAIL_DOMAIN", "gesemville.school")
        self.media_ttl_days = int(e.get("MEDIA_TTL_DAYS", "180"))
        self.drive_interval = int(e.get("DRIVE_BACKUP_SECONDS", "300"))
        self.env = e


def create_app(config=None, drive_backend="env", paystack_api=None, start_background=True):
    cfg = config or Config()
    if not cfg.secret or len(cfg.secret) < 24:
        raise RuntimeError("Set GIA_SECRET to a long random string (24+ characters).")
    os.makedirs(cfg.data_dir, exist_ok=True)
    media_dir = os.path.join(cfg.data_dir, "media")
    os.makedirs(media_dir, exist_ok=True)
    db_path = os.path.join(cfg.data_dir, cfg.db_name)

    backend = backend_from_env(cfg.env) if drive_backend == "env" else drive_backend
    restored = restore_if_missing(backend, cfg.db_name, db_path)
    if not os.path.exists(db_path) and os.path.exists(cfg.seed_db):
        shutil.copyfile(cfg.seed_db, db_path)
        restored = "seeded"
    if not os.path.exists(db_path):
        raise RuntimeError("No database: put the merged school database in server/seed/ "
                           "or configure Google Drive so it can be restored.")
    log.info("Database ready (%s)", restored)

    db = MasterDB(db_path)
    counts = {t: db.query(f"SELECT COUNT(*) FROM {t}")[0][0] for t in ("staff_auth_ledger", "staff", "students")
              if db.has_table(t)}
    log.warning("Server loaded %s  (%s)", db_path, ", ".join(f"{k}: {v}" for k, v in counts.items()))
    mirror = DriveMirror(db, backend, cfg.db_name, cfg.drive_interval)
    if start_background:
        mirror.start()
    api = paystack_api or (PaystackAPI(cfg.paystack_secret) if cfg.paystack_secret else None)
    limiter = Limiter()

    app = Flask(__name__)
    app.config["MAX_CONTENT_LENGTH"] = 9 * 1024 * 1024
    app.gia = {"db": db, "mirror": mirror, "cfg": cfg, "limiter": limiter}

    # ------------------------------------------------------------- helpers
    def fail(msg, status=400, **extra):
        return jsonify(ok=False, message=msg, **extra), status

    def needs_login(fn):
        @wraps(fn)
        def wrapper(*a, **kw):
            h = request.headers.get("Authorization", "")
            if not h.startswith("Bearer "):
                return fail("Please log in.", 401)
            try:
                claims = read_token(cfg.secret, h[7:])
            except AuthError as e:
                return fail(str(e), 401)
            request.claims = claims
            request.scope = Scope.from_claims(claims)
            return fn(*a, **kw)
        return wrapper

    def admin_only(fn):
        @wraps(fn)
        def wrapper(*a, **kw):
            if request.claims["role"] != ADMIN:
                return fail("Administrators only.", 403)
            return fn(*a, **kw)
        return wrapper

    @app.errorhandler(413)
    def too_big(_):
        return fail("That upload is too large.", 413)

    @app.errorhandler(Exception)
    def boom(exc):
        if hasattr(exc, "code") and isinstance(exc.code, int) and exc.code < 500:
            return fail(getattr(exc, "description", "Error"), exc.code)
        log.exception("Unhandled error")
        return fail("Server error. Please try again.", 500)

    # -------------------------------------------------------------- health
    @app.get("/health")
    def health():
        return jsonify(ok=True, epoch=db.epoch, rev=db.max_rev(),
                       drive=bool(backend), drive_last_ok=mirror.last_ok)

    # --------------------------------------------------------------- login
    @app.post("/api/login")
    def login():
        body = request.get_json(silent=True) or {}
        ident = str(body.get("identifier", "")).strip()
        password = str(body.get("password", ""))
        want_role = body.get("role")
        ip = request.headers.get("X-Forwarded-For", request.remote_addr or "?").split(",")[0].strip()
        try:
            limiter.check(("ip", ip), ("id", ident.lower()))
        except AuthError as e:
            return fail(str(e), e.status)
        accounts = find_accounts(db, ident, password)
        if want_role:
            accounts = [a for a in accounts if a["role"] == want_role]
        if not accounts:
            limiter.fail(("ip", ip), ("id", ident.lower()))
            log.warning("login refused for %r: %s", ident,
                        "wrong password" if account_exists(db, ident)
                        else "no such ID/e-mail/username in the database this server loaded")
            return fail("Invalid ID/email or password.", 401)
        if len(accounts) > 1:
            return jsonify(ok=False, ambiguous=True, message="Who is logging in?",
                           choices=[{"role": a["role"], "name": a["name"]} for a in accounts]), 200
        limiter.clear(("ip", ip), ("id", ident.lower()))
        a = accounts[0]
        claims = {k: a[k] for k in ("role", "uid", "name", "chat_key", "cls", "srole")}
        return jsonify(ok=True, token=make_token(cfg.secret, claims),
                       user={**a, "id": a["uid"]}, epoch=db.epoch)

    @app.post("/api/password")
    @needs_login
    def change_password():
        body = request.get_json(silent=True) or {}
        old, new = str(body.get("old", "")), str(body.get("new", ""))
        if len(new) < 4:
            return fail("Password must be at least 4 characters.")
        c = request.claims
        login_name = c["name"] if c["uid"].startswith("L") else c["uid"]   # ledger admins log in by username
        accounts = [a for a in find_accounts(db, login_name, old)
                    if a["uid"] == c["uid"] and a["role"] == c["role"]]
        if not accounts:
            return fail("Current password is wrong.", 403)
        src = accounts[0]["source"]
        if src == "ledger":
            db.run("UPDATE staff_auth_ledger SET password_hash=? WHERE id=?", (new, c["uid"][1:]))
            db.log_key("staff_auth_ledger", {"username": c["name"]}, c["uid"])
        elif src == "staff":
            db.run("UPDATE staff SET password=? WHERE id=?", (new, c["uid"]))
            db.log_key("staff", {"id": c["uid"]}, c["uid"])
        else:
            db.run("UPDATE students SET password=? WHERE id=?", (new, c["uid"]))
            db.log_key("students", {"id": c["uid"]}, c["uid"])
        return jsonify(ok=True)

    # ---------------------------------------------------------------- sync
    @app.get("/api/sync/schema")
    @needs_login
    def schema():
        sc = request.scope
        tables = {t: db.create_sql(t) for t in KEYS if sc.can_read_table(t) and db.has_table(t)}
        return jsonify(ok=True, epoch=db.epoch, tables=tables)

    @app.get("/api/sync/pull")
    @needs_login
    def pull():
        sc = request.scope
        try:
            since = int(request.args.get("since", "0"))
        except ValueError:
            since = 0
        if request.args.get("epoch") != db.epoch and since != 0:
            return jsonify(ok=True, reset=True, epoch=db.epoch)
        out, last, scanned = {}, since, 0
        for rev, tbl, op, kj in db.changes_after(since, 5000):
            last = rev
            scanned += 1
            if not sc.can_read_table(tbl):
                continue
            key = json.loads(kj)
            if sc.quick_reject(tbl, key):
                continue
            item = {"t": tbl, "op": "del", "key": key}
            if op == "put":
                row = db.fetch(tbl, key)
                if row is not None:
                    visible = sc.filter_row(db, tbl, row)
                    if visible is not None:
                        item = {"t": tbl, "op": "put", "key": key, "row": row_to_json(visible)}
            if item["op"] == "del" and since == 0:
                continue                      # first download: nothing to delete yet
            out[(tbl, kj)] = item
            if len(out) >= 1000:
                break
        resp = {"ok": True, "epoch": db.epoch, "rev": last, "more": last < db.max_rev(),
                "changes": list(out.values())}
        if sc.role == STUDENT:
            resp["class_stats"] = class_stats(sc)
        return jsonify(resp)

    def class_stats(sc):
        rows = db.query(
            "SELECT ss.session AS session, ss.term AS term, AVG(COALESCE(ss.total,0)) AS avg_total "
            "FROM student_scores ss JOIN students st ON st.id = ss.student_id "
            "WHERE st.class_name = (SELECT class_name FROM students WHERE id=?) "
            "GROUP BY ss.session, ss.term", (sc.uid,))
        cls = db.fetch("students", {"id": sc.uid})
        name = cls["class_name"] if cls is not None else ""
        return [{"class_name": name, "session": r["session"], "term": r["term"],
                 "avg_total": r["avg_total"]} for r in rows]

    @app.post("/api/sync/push")
    @needs_login
    def push():
        sc = request.scope
        body = request.get_json(silent=True) or {}
        changes = body.get("changes") or []
        if len(changes) > MAX_PUSH:
            return fail(f"Send at most {MAX_PUSH} changes at a time.")
        results = []
        who = f"{sc.role}:{sc.uid}"
        for ch in changes:
            tbl, op = ch.get("t"), ch.get("op")
            try:
                if tbl not in KEYS or op not in ("put", "del"):
                    raise Denied("bad change")
                sc.check_write(tbl, op)
                if op == "del":
                    key = {c: ch.get("key", {}).get(c) for c in KEYS[tbl]}
                    db.delete(tbl, key, who)
                    results.append({"status": "ok"})
                    continue
                row = row_from_json(ch.get("row") or {})
                row, allowed = sc.sanitize_put(db, tbl, row)
                if tbl == "messages":
                    row = _fix_message(row, sc)
                if tbl == "students" and sc.role != ADMIN and db.fetch("students", {"id": row.get("id")}) is None:
                    raise Denied("only an administrator can add students")
                status = db.put(tbl, row, who, allowed_columns=allowed)
                results.append({"status": "ok", "detail": status})
            except Denied as e:
                results.append({"status": "denied", "message": str(e)})
            except RowError as e:
                results.append({"status": "error", "message": str(e)})
        return jsonify(ok=True, results=results)

    def _fix_message(row, sc):
        row = dict(row)
        existing = db.fetch("messages", {"global_id": row.get("global_id")})
        if row.get("sender") == "student" and sc.role != STUDENT:
            return row                              # is_read update only (columns limited elsewhere)
        if row.get("kind") in ("image", "voice"):
            name = row.get("media_name") or ""
            have = MEDIA_RE.match(name) and os.path.exists(os.path.join(media_dir, name))
            if existing is not None and existing["media_status"] == "delivered":
                row.pop("media_status", None)
            else:
                row["media_status"] = "sent" if have else "queued"
        return row

    # --------------------------------------------------------------- media
    def _can_read_media(sc, name):
        rows = db.query("SELECT student_id, staff_key FROM messages WHERE media_name=?", (name,))
        for r in rows:
            if sc.role == STUDENT and str(r["student_id"]) == sc.uid:
                return True
            if sc.role != STUDENT and r["staff_key"] in (sc.chat_key, "OFFICE" if sc.role == ADMIN else None):
                return True
        owner = db.query("SELECT owner FROM gia_media WHERE name=?", (name,))
        return bool(owner) and owner[0]["owner"] == f"{sc.role}:{sc.uid}"

    @app.put("/api/media/<name>")
    @needs_login
    def media_put(name):
        if not MEDIA_RE.match(name):
            return fail("Bad file name.")
        ext = name.rsplit(".", 1)[1]
        kind = "image" if ext in IMAGE_EXT else "voice"
        data = request.get_data(cache=False)
        if not data or len(data) > MAX_BYTES[kind]:
            return fail("File empty or too large.", 413)
        if kind == "image" and not (data.startswith(b"\xff\xd8\xff") or data.startswith(b"\x89PNG\r\n\x1a\n")):
            return fail("That is not a JPG or PNG picture.")
        sc = request.scope
        prior = db.query("SELECT owner FROM gia_media WHERE name=?", (name,))
        if prior and prior[0]["owner"] != f"{sc.role}:{sc.uid}":
            return fail("Not allowed.", 403)
        with open(os.path.join(media_dir, name), "wb") as fh:
            fh.write(data)
        db.run("INSERT OR REPLACE INTO gia_media(name,owner,kind,size,created) VALUES (?,?,?,?,?)",
               (name, f"{sc.role}:{sc.uid}", kind, len(data), time.time()))
        return jsonify(ok=True)

    @app.get("/api/media/<name>")
    @needs_login
    def media_get(name):
        if not MEDIA_RE.match(name):
            return fail("Bad file name.")
        path = os.path.join(media_dir, name)
        if not os.path.exists(path) or not _can_read_media(request.scope, name):
            return fail("Not found.", 404)
        with open(path, "rb") as fh:
            data = fh.read()
        ext = name.rsplit(".", 1)[1]
        mime = "image/jpeg" if ext in ("jpg", "jpeg") else "image/png" if ext == "png" else "application/octet-stream"
        return Response(data, mimetype=mime, headers={"Cache-Control": "private, no-store"})

    @app.post("/api/media/<name>/ack")
    @needs_login
    def media_ack(name):
        sc = request.scope
        if not MEDIA_RE.match(name) or not _can_read_media(sc, name):
            return fail("Not found.", 404)
        sender = "staff" if sc.role == STUDENT else "student"
        for r in db.query("SELECT global_id FROM messages WHERE media_name=? AND sender=? "
                          "AND COALESCE(media_status,'')<>'delivered'", (name, sender)):
            db.run("UPDATE messages SET media_status='delivered' WHERE global_id=?", (r["global_id"],))
            db.log_key("messages", {"global_id": r["global_id"]}, f"{sc.role}:{sc.uid}")
        return jsonify(ok=True)

    # ------------------------------------------------------------ payments
    def _need_paystack():
        if api is None:
            raise PayError("Online payment is not set up yet. Please pay at the school office.", 503)

    @app.post("/api/pay/initialize")
    @needs_login
    def pay_init():
        if request.claims["role"] != STUDENT:
            return fail("Only students pay through the app.", 403)
        try:
            _need_paystack()
            body = request.get_json(silent=True) or {}
            cb = f"{cfg.public_base_url}/pay/done" if cfg.public_base_url else ""
            res = start_payment(db, api, request.claims, body.get("amount"),
                                         body.get("description", "School Fee"), cfg.email_domain, cb)
        except PayError as e:
            return fail(str(e), e.status)
        return jsonify(ok=True, **res)

    @app.get("/api/pay/verify/<reference>")
    @needs_login
    def pay_verify(reference):
        try:
            _need_paystack()
            rows = db.query("SELECT student_id FROM portal_paystack_payments WHERE reference=?", (reference,))
            if not rows or str(rows[0]["student_id"]) != request.claims["uid"]:
                return fail("Unknown payment.", 404)
            state, kobo = api.verify(reference)
            res = settle(db, reference, state, kobo)
        except PayError as e:
            return fail(str(e), e.status)
        return jsonify(ok=True, **res)

    @app.post("/api/pay/webhook")
    def pay_webhook():
        raw = request.get_data()
        if not webhook_signature_ok(cfg.paystack_secret, raw, request.headers.get("x-paystack-signature", "")):
            return Response("bad signature", 401)
        try:
            event = json.loads(raw)
        except ValueError:
            return Response("bad json", 400)
        if event.get("event") == "charge.success":
            data = event.get("data") or {}
            ref = data.get("reference", "")
            if str(data.get("status", "")).lower() == "success":
                settle(db, ref, "success", int(data.get("amount") or 0))
        return Response("ok", 200)

    @app.get("/pay/done")
    def pay_done():
        return Response(
            "<!doctype html><meta name=viewport content='width=device-width,initial-scale=1'>"
            "<body style='font-family:sans-serif;text-align:center;padding:48px 20px'>"
            "<div style='font-size:64px;color:#43A047'>&#10003;</div><h2>Thank you</h2>"
            "<p>Please return to the <b>Gesemville app</b>.<br>Your receipt appears there in a few seconds.</p></body>",
            mimetype="text/html")

    # --------------------------------------------------------------- admin
    @app.get("/api/admin/status")
    @needs_login
    @admin_only
    def status():
        return jsonify(ok=True, rev=db.max_rev(), epoch=db.epoch, drive_configured=bool(backend),
                       drive_last_ok=mirror.last_ok, drive_error=mirror.last_error)

    @app.post("/api/admin/backup")
    @needs_login
    @admin_only
    def backup_now():
        ok = mirror.sync_now(force=True)
        return jsonify(ok=ok, drive_error=mirror.last_error)

    def purge_media():
        cutoff = time.time() - cfg.media_ttl_days * 86400
        for r in db.query("SELECT name FROM gia_media WHERE created<?", (cutoff,)):
            try:
                os.remove(os.path.join(media_dir, r["name"]))
            except OSError:
                pass
            db.run("DELETE FROM gia_media WHERE name=?", (r["name"],))
    app.purge_media = purge_media
    return app


# ============================================================================ run directly
def _preview_logins(db):
    a = db.query("SELECT username, password_hash FROM staff_auth_ledger LIMIT 1")
    t = db.query("SELECT email, password FROM staff WHERE role='CLASS TEACHER' AND email<>'' LIMIT 1")
    s = db.query("SELECT id, password FROM students WHERE password<>'' LIMIT 1")
    print("\n=== PREVIEW LOGINS (copy into the app) ===")
    if a:
        print("ADMIN  :", a[0][0], "/", a[0][1])
    if t:
        print("TEACHER:", t[0][0], "/", t[0][1])
    if s:
        print("STUDENT:", s[0][0], "/", s[0][1])
    print("==========================================\n")


if __name__ == "__main__":
    import argparse
    import secrets
    import tempfile

    ap = argparse.ArgumentParser(description="GIA cloud server")
    ap.add_argument("--preview", action="store_true",
                    help="throw-away copy of the database, random secret, listens on 127.0.0.1 only")
    ap.add_argument("--host", default=None)
    ap.add_argument("--port", type=int, default=int(os.environ.get("PORT", "8000")))
    args = ap.parse_args()
    env = dict(os.environ)
    if args.preview:
        env.setdefault("QWERTY7654£5HHMHBVFGHJMJJJYCSW", secrets.token_urlsafe(40))
        env["GIA_DATA_DIR"] = tempfile.mkdtemp(prefix="gia_preview_")
        logging.basicConfig(level=logging.WARNING)
    else:
        logging.basicConfig(level=os.environ.get("LOG_LEVEL", "INFO"))
    flask_app = create_app(Config(env), start_background=not args.preview, drive_backend=None if args.preview else "env")
    if args.preview:
        _preview_logins(flask_app.gia["db"])
    flask_app.run(host=args.host or ("127.0.0.1" if args.preview else "0.0.0.0"), port=args.port, threaded=True)
