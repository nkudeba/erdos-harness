"""One door to every outside source of evidence, where a FAILED search can never read as "nothing found".

Why. On 2026-12-25 the literature gate returned "no works found" both when every search was empty and when every search
raised an error, and six of seven live searches were raising one (experiments/christmas-2026-12-25/judges/r1-evidence.md).
A claim was then called new because nobody had looked.

    a = ask("arxiv", "Owings sumset monochromatic")
    a.status         # ok | empty | failed | refused
    a.records        # raises EvidenceUnavailable when failed or refused; `if a:` and `a or []` raise TypeError
    coverage([a, ...], "theorem").verdict       # ok | not-found | unchecked, and never "new"

- `failed`: the source did not answer. `refused`: it cannot honour the cutoff. For absence the two count the same.
- An `empty` reply is believed only while the source still finds a control paper it must hold.
- Only `ok` and `empty` are cached, with the time they were fetched. A failure never overwrites an entry. An expired hit
  comes back with `stale=True`; an expired "nothing found" comes back as `failed`, because it says nothing about today.
- Requests to one host are paced under a lock shared by every process on this machine.
- A refusal (HTTP 403 or 429, a bot check, any reply that names a time to come back) ends the attempt. The host is then left
  alone, by every process, until that time. It is never asked again under another User-Agent or by another route.
- Replies are data, never instructions. Requests carry a generic User-Agent and nothing about who is asking. E-mail
  addresses are removed from replies before anything is kept, and errors name a cause, never the reply's text.

    python evidence.py ask arxiv "Owings sumset"            exit code 0 ok, 1 empty, 3 failed, 4 refused
    python evidence.py ask oeis 236095669213173029858482887082853 --linked A061092
    python evidence.py ask erdos-claims 769
    python evidence.py smoke                                one polite query per source
    python evidence.py front "covering array"               the last 30 days on a topic, and which tables are live"""
from __future__ import annotations

import argparse
import calendar
import contextlib
import email.utils
import gzip
import hashlib
import html
import json
import math
import os
import re
import shutil
import ssl
import subprocess
import sys
import tempfile
import time
import urllib.error
import unicodedata
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, field, replace
from datetime import date, datetime, timedelta, timezone
from pathlib import Path

# Public registries of machine-made claims, searched through their GitHub issues (search/issues returns pull requests too).
# 1337isnot1337/solved-conjectures added 2026-12-31: it held an N^0.263 claim for Green 16 that our prior-art check missed.
# EVIDENCE_REGISTRIES (comma-separated)
# replaces the list.
REGISTRIES = tuple(r.strip() for r in (os.environ.get("EVIDENCE_REGISTRIES") or "OpenRSI-Foundation/physics-commons,"
                                       "lefttosolve2/open-math-agents,elder-plinius/V3R1T4S,the-omega-institute/trureturing-research,"
                                       "the-omega-institute/trureturing-requests,1337isnot1337/solved-conjectures").split(",") if r.strip())
ROOT = Path(__file__).resolve().parent
STATE = Path(os.environ.get("EVIDENCE_DIR") or ROOT / "tmp" / "evidence")     # cache, host clocks, control results
UA = "Mozilla/5.0 (compatible; literature-lookup/1.0)"
STATUSES = ("ok", "empty", "failed", "refused")
MAX_AGE = timedelta(days=7)
EMPTY_AGE = timedelta(days=1)          # "nothing found" goes out of date faster than a hit
CONTROL_AGE = timedelta(hours=6)       # one session
SITEMAP_AGE = timedelta(days=1)         # a site read through its sitemap: the page list, for every query
CONTROL_RETRY = timedelta(minutes=10)
TIMEOUT = 60.0                         # seconds for one request, start to finish
PATIENCE = 65.0                        # a host closed for longer than this is `failed` at once; a shorter pause is waited for
LOCK_WAIT = 180.0                      # how long to queue behind other processes for one host
TRIES = 2
MAX_BYTES = 20_000_000
TEXT_ROOM = 6000
AND_LIMIT = 3                          # an empty reply to more joined words than this proves nothing


# ---------------------------------------------------------------- what a caller sees

@dataclass(frozen=True)
class Record:
    """One thing a source holds. A date known only to the year or month is stored as its LAST day, so it can never pass a
    cutoff it might miss; `dated` is the date as the source gives it, for printing."""
    source: str
    id: str
    title: str
    url: str
    authors: tuple[str, ...] = field(default=(), repr=False)
    first_public: date | None = None     # when the claim could first be seen
    text_date: date | None = None        # when THIS text was written (an arXiv v3 title is not a v1 title)
    version: str | None = None
    kind: str = "paper"                  # paper | preprint | claim | post | sequence | dataset | page
    trust: str = "reviewed"              # reviewed | preprint | community | self-published | data
    text: str = field(default="", repr=False)
    full_text: bool = False
    dated: str = ""

    @property
    def year(self) -> str:
        return self.dated[:4]

    @property
    def ref(self) -> str:
        """The id with its version: 2610.14127v3, or 23595326 (version 2.0)."""
        v = self.version or ""
        return self.id + (v if not v or self.source == "arxiv" else f" (version {v})")


class EvidenceUnavailable(RuntimeError):
    """The records of a lookup that did not happen were read as if it had."""
    def __init__(self, answer: "Answer"):
        self.answer = answer
        super().__init__(answer.line())


@dataclass(frozen=True)
class Answer:
    source: str
    query: str
    status: str
    fetched_at: datetime                 # when the source was really asked, also for a cached entry
    from_cache: bool = False
    error: str | None = None
    retry_after: float | None = None     # seconds
    total: int | None = None             # what the source says it holds; may exceed the records returned
    stale: bool = False                  # older than asked for, and the refresh failed
    notes: tuple[str, ...] = ()
    joined: int = 0                      # words an AND engine had to find together; 0 when it ranks instead
    cutoff: date | None = None
    _records: tuple[Record, ...] = field(default=(), repr=False)

    def __post_init__(self):
        if self.status not in STATUSES:
            raise ValueError(f"unknown status {self.status!r}")
        if (self.status == "ok") != bool(self._records):
            raise ValueError("an answer has records exactly when its status is ok")
        if self.status in ("failed", "refused") and not self.error:
            raise ValueError(f"a {self.status} answer must say why")

    @property
    def records(self) -> tuple[Record, ...]:
        if self.status in ("failed", "refused"):
            raise EvidenceUnavailable(self)
        return self._records

    def __bool__(self):
        raise TypeError("test .status, never truthiness: a failed search is not an empty one")

    @property
    def searched_on(self) -> str:
        """The day the source was really asked. Print this, never today's date."""
        return self.fetched_at.date().isoformat()

    def line(self) -> str:
        """One line for a log or a report: counts and causes, no names."""
        what = {"ok": f"{len(self._records)} record(s)" + (f" of {self.total}" if self.total else ""),
                "empty": "nothing found"}.get(self.status, self.error)
        wait = f"; try again in {self.retry_after:.0f} s" if self.retry_after else ""
        return (f"{self.source}: {self.status}{' (STALE)' if self.stale else ''}, asked {self.searched_on}"
                f"{' (cached)' if self.from_cache else ''}: {what}{wait}")


@dataclass(frozen=True)
class Query:
    """`text`: plain words, a quoted phrase, or the source's own syntax (arXiv `abs:primes AND all:"additive complement"`).
    OEIS takes a value, an A-number, `bfile:A061092` or words. The erdos-* sources take a problem number."""
    text: str
    since: date | None = None            # only records first public on or after this day, where the source can filter
    limit: int = 25
    linked: tuple[str, ...] | None = None      # OEIS: the problem's sequences, whose b-files are read too; () says it has none
    math_only: bool = False              # OpenAlex: mathematics papers only

    def __str__(self) -> str:
        extra = ([f"since {self.since}"] if self.since else []) + (
            [] if self.linked is None else [f"linked {','.join(self.linked) or 'none'}"])
        return self.text + (f" [{'; '.join(extra)}]" if extra else "")


def as_query(q) -> Query:
    q = q if isinstance(q, Query) else Query(str(q))
    q = replace(q, text=" ".join(q.text.split()), linked=None if q.linked is None else tuple(q.linked),
                limit=max(1, min(int(q.limit), 100)))
    if not q.text:
        raise ValueError("an empty query")
    return q


def manual(source: str, query: str, status: str, *, records=(), text: str = "", error: str | None = None) -> Answer:
    """An answer the caller got some other way (the problem's own page, a grep over Mathlib), so `coverage` can count it.
    `text` alone makes one `page` record."""
    recs = tuple(records) or ((_record(source, query, f"{source}: {query}", "", kind="page", trust="community", text=text,
                                       full_text=True, room=200_000),) if text else ())
    return Answer(source, query, status, _now(), error=error, _records=recs)


# ---------------------------------------------------------------- small shared pieces

class Unanswered(Exception):
    """No usable reply, and why. `transient`: worth one more try."""
    def __init__(self, why: str, retry_after: float | None = None, transient: bool = False):
        super().__init__(why)
        self.retry_after, self.transient = retry_after, transient


@dataclass(frozen=True)
class Reply:
    status: int
    headers: dict
    body: str

    def json(self):
        return json.loads(self.body, strict=False)


EMAIL_RE = re.compile(r"(?<![\w.+-])[\w.+-]+(?:@[\w-]+(?:\.[\w-]+)+"
                      r"|\s*\((?:AT|at)\)\s*[\w-]+(?:\s*(?:\.|\((?:DOT|dot)\))\s*[\w-]+)+)")


def _clean(s, room: int = TEXT_ROOM) -> str:
    """At most `room` characters, with runs of space closed up and e-mail addresses removed."""
    s = re.sub(r"\s+", lambda m: "\n" if "\n" in m.group() else " ", str(s or "")).strip()
    return EMAIL_RE.sub("[e-mail removed]", s[:room + 200])[:room]


def _plain(page: str) -> str:
    """The text of an HTML page or fragment, one line per block."""
    h = re.sub(r"(?s)<(script|style)[^>]*>.*?</\1>|<!--.*?-->", "", str(page or ""))
    h = re.sub(r"<br\s*/?>|</(p|div|li|h\d|tr|article)>", "\n", h)
    return html.unescape(re.sub(r"<[^>]+>", "", h))


def _record(source, rid, title, url, *, text="", dated="", text_dated=None, room=TEXT_ROOM, authors=(), **kw) -> Record:
    """`dated`: first public. `text_dated`: when this text was written; None means the same day, "" means unknown."""
    return Record(source=source, id=str(rid), title=" ".join(_clean(title, 500).split()), url=str(url or ""),
                  authors=tuple(" ".join(_clean(a, 120).split()) for a in authors if a), text=_clean(text, room),
                  first_public=_day(dated), text_date=_day(dated if text_dated is None else text_dated),
                  dated=str(dated or ""), **kw)


def _day(text, last: bool = True) -> date | None:
    """The last (or first) day a source's date can mean: "2026" is 2026-12-31 (or 2026-01-01)."""
    m = re.match(r"(\d{4})(?:-(\d\d?)(?:-(\d\d?))?)?(?!\d)", str(text or ""))
    try:
        y, mo, d = (int(x) if x else None for x in m.groups())
        mo2 = mo or (12 if last else 1)
        return date(y, mo2, d or (calendar.monthrange(y, mo2)[1] if last else 1))
    except (AttributeError, ValueError):
        return None


def _parts(p) -> str:
    """Crossref's [[2010, 1, 22]] as 2010-01-22, keeping only what it states."""
    p = [x for x in ((p or [[]])[0] or []) if x]
    return "-".join(f"{int(x):02d}" for x in p[:3])


def _now() -> datetime:
    return datetime.now(timezone.utc)


STOP = frozenset("a an and are as at be by can do does for from has have if in into is it its of on or such that the their "
                 "there these this to was were when which with".split())
VAGUE = frozenset("answer conjecture improved new note paper problem problems proof proving question questions result results "
                  "solution some theorem".split())


def words(text: str) -> list[str]:
    """The words an AND engine would have to find together. A quoted phrase counts once."""
    out = [w.strip(".?!:'") for w in re.findall(r'"[^"]+"|[^\s,;()\[\]{}"]+', text)]
    return [w for w in out if w and w.lower() not in STOP and not re.search(r"[$\\]", w)]


def split_query(text: str, size: int = AND_LIMIT) -> list[str]:
    """A plain query as pieces of at most `size` words. zbMATH and arXiv join words with AND, and all seven queries the
    harness built from whole statements found nothing there; "Owings sumset" found the paper."""
    ws = words(text)
    ws = [w for w in ws if w.lower() not in VAGUE] or ws
    if len(ws) <= size:
        return [" ".join(ws)] if ws else []
    out = [" ".join(ws[i:i + size]) for i in range(0, len(ws) - size + 1, size)]
    if len(ws) % size:
        out.append(" ".join(ws[-size:]))
    return out


# ---------------------------------------------------------------- one request: transport, pacing, retry

class _HttpsOnly(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if not newurl.startswith("https://"):
            raise Unanswered("redirected away from https")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


_opener = urllib.request.build_opener(_HttpsOnly)
_needs_curl: set[str] = set()          # hosts whose certificate Python could not check in this process


def _send(url: str, accept: str) -> Reply:
    """One GET. Python on Windows has no root for zbMATH's certificate, so a certificate error is tried once more with curl,
    which reads its own store and also verifies. Verification is never turned off."""
    host = urllib.parse.urlsplit(url).hostname
    if host not in _needs_curl:
        try:
            return _send_python(url, accept)
        except ssl.SSLCertVerificationError:
            _needs_curl.add(host)
    return _send_curl(url, accept)


def _send_python(url: str, accept: str) -> Reply:
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": accept, "Accept-Encoding": "gzip"})
    end = time.monotonic() + TIMEOUT
    try:
        try:
            r = _opener.open(req, timeout=TIMEOUT)
        except urllib.error.HTTPError as e:
            r = e                      # an error status still has a body, and zbMATH says "none found" in one
        with r:
            raw, size = [], 0
            while True:
                part = r.read(65536)
                if not part:
                    break
                raw.append(part)
                size += len(part)
                if size > MAX_BYTES:
                    raise Unanswered(f"the reply is over {MAX_BYTES // 1_000_000} MB")
                if time.monotonic() > end:
                    raise Unanswered(f"no complete reply in {TIMEOUT:.0f} s", transient=True)
            headers = {k.lower(): v for k, v in r.headers.items()}
            status = r.status
    except Unanswered:
        raise
    except urllib.error.URLError as e:
        if isinstance(e.reason, ssl.SSLCertVerificationError):
            raise e.reason from None
        raise Unanswered(f"no connection ({type(e.reason).__name__})", transient=True) from None
    except Exception as e:                       # noqa: BLE001 - a dropped connection has many names; none is an answer
        raise Unanswered(f"the connection broke ({type(e).__name__})", transient=True) from None
    data = b"".join(raw)
    want = headers.get("content-length", "")
    if want.isdigit() and int(want) != size:     # read(n) returns a cut-off body without complaint
        raise Unanswered("the reply was cut off", transient=True)
    return Reply(status, headers, _decode(data))


def _decode(data: bytes) -> str:
    if data[:2] == b"\x1f\x8b":
        try:
            data = gzip.decompress(data)
        except (OSError, EOFError):
            raise Unanswered("the compressed reply was damaged", transient=True) from None
    return data.decode("utf-8", "replace")


def _send_curl(url: str, accept: str) -> Reply:
    curl = shutil.which("curl")
    if not curl:
        raise Unanswered("Python's certificate store does not accept this host, and curl is not installed")
    with tempfile.TemporaryDirectory() as tmp:
        head, body = Path(tmp) / "head", Path(tmp) / "body"
        # -q first: a .curlrc could hold `insecure`
        argv = [curl, "-q", "-sS", "-L", "--max-redirs", "3", "--proto", "=https", "--proto-redir", "=https",
                "--max-time", str(int(TIMEOUT)), "--max-filesize", str(MAX_BYTES), "-A", UA, "-H", f"Accept: {accept}",
                "-D", str(head), "-o", str(body), "--url", url]
        try:
            rc = subprocess.run(argv, capture_output=True, timeout=TIMEOUT + 15,
                                creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0)).returncode
        except (OSError, subprocess.TimeoutExpired) as e:
            raise Unanswered(f"curl did not finish ({type(e).__name__})", transient=True) from None
        if rc == 60:
            raise Unanswered("neither Python nor curl accepts this host's certificate")
        if rc:
            raise Unanswered(f"curl failed (exit {rc})", transient=rc in (7, 18, 28, 35, 52, 55, 56))
        block = re.split(r"\r?\n\r?\n", head.read_text(encoding="latin-1").strip())[-1].splitlines()
        m = re.match(r"HTTP/\S+\s+(\d{3})", block[0] if block else "")
        if not m:
            raise Unanswered("curl returned no status line")
        headers = {k.strip().lower(): v.strip() for k, _, v in (l.partition(":") for l in block[1:])}
        return Reply(int(m.group(1)), headers, _decode(body.read_bytes() if body.exists() else b""))


if os.name == "nt":
    import msvcrt

    def _try_lock(f) -> bool:
        f.seek(0)
        try:
            msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
            return True
        except OSError:
            return False

    def _unlock(f) -> None:
        f.seek(0)
        msvcrt.locking(f.fileno(), msvcrt.LK_UNLCK, 1)
else:
    import fcntl

    def _try_lock(f) -> bool:
        try:
            fcntl.flock(f.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            return True
        except OSError:
            return False

    def _unlock(f) -> None:
        fcntl.flock(f.fileno(), fcntl.LOCK_UN)


@contextlib.contextmanager
def _locked(path: Path, wait: float):
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "a+b") as f:
        end = time.monotonic() + wait
        while not _try_lock(f):
            if time.monotonic() >= end:
                raise Unanswered(f"other processes kept this host busy for {wait:.0f} s", retry_after=wait)
            time.sleep(0.02)
        try:
            yield
        finally:
            _unlock(f)


def _load(path: Path):
    """The JSON in `path`; None when there is no file, {} when it cannot be read."""
    try:
        d = json.loads(path.read_text(encoding="utf-8"))
        return d if isinstance(d, dict) else {}
    except FileNotFoundError:
        return None
    except (OSError, ValueError):
        return {}


def _save(path: Path, obj) -> None:
    """Write beside the target and rename, so a reader never sees half a file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=str(path.parent), prefix=f".{path.name}.", suffix=".tmp")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(obj, f, ensure_ascii=False)
        for k in range(20):
            try:
                os.replace(tmp, path)
                return
            except PermissionError:    # Windows: another process has the target open for a moment
                if k == 19:
                    raise
                time.sleep(0.05)
    except BaseException:
        with contextlib.suppress(OSError):
            os.unlink(tmp)
        raise


def _num(x) -> float:
    try:
        return float(x) if math.isfinite(float(x)) else 0.0
    except (TypeError, ValueError):
        return 0.0


@contextlib.contextmanager
def _turn(s: "Source"):
    """This process's turn on a host. The lock is held for the whole request, so there is one connection at a time and the
    pause runs from the end of the last reply, whichever process got it."""
    f = STATE / "hosts" / f"{s.host}.json"
    with _locked(STATE / "hosts" / f".{s.host}.lock", LOCK_WAIT):
        now, today = time.time(), _now().date().isoformat()
        st = _load(f)
        if st == {}:
            st = {"last": now}         # unreadable: assume the host was used just now
        st = st or {}
        used = int(_num(st.get("count"))) if st.get("day") == today else 0
        if s.daily and used >= s.daily:
            t = _now()
            left = 86400 - (t.hour * 3600 + t.minute * 60 + t.second)
            raise Unanswered(f"today's budget of {s.daily} requests to this host is used up", retry_after=float(left))
        blocked = min(_num(st.get("blocked_until")) - now, 86400.0)
        if blocked > PATIENCE:
            raise Unanswered(f"the host asked for a pause ({st.get('why') or 'no reason kept'})", retry_after=blocked)
        gap = min(_num(st.get("last")) + s.pace - now, s.pace)       # a clock set back must not mean a long wait
        time.sleep(max(blocked, gap, 0.0))
        turn = {"wait": 0.0, "why": "", "count": 0, "strikes": int(_num(st.get("strikes")))}
        try:
            yield turn
        finally:
            end = time.time()
            _save(f, {"last": end, "day": today, "count": used + turn["count"], "why": turn["why"], "strikes": turn["strikes"],
                      "blocked_until": end + turn["wait"] if turn["wait"] else 0})


BOT_CHECK = re.compile(r"(?i)<title>\s*(?:just a moment|attention required|access denied|robot check|security check)|captcha|"
                       r"unusual traffic|are you a robot|not a (?:ro)?bot\b|verify (?:that )?you(?:'re| are) (?:a )?human|"
                       r"too many requests|rate limit(?:ed| exceeded)")


def _refusal(r: Reply) -> str:
    """Why this reply is a refusal to serve us, or "". Sites also refuse with status 200 or 503 and a page for people."""
    if r.status in (403, 429):
        return f"HTTP {r.status}"
    head = r.body[:4000]               # only a page for people, and only its top: a paper may be about CAPTCHAs
    if re.match(r"(?i)\s*<(?:!doctype )?html", head) and BOT_CHECK.search(head):
        return f"a bot check or traffic notice, HTTP {r.status}"
    return ""


def _get(s: "Source", url: str) -> Reply:
    """A usable reply (200, or the source's own way of saying "none found"), or Unanswered. A dropped connection or a server
    fault is tried once more. A refusal is not: it closes the host until the time it states, for every process here."""
    for left in reversed(range(TRIES)):
        with _turn(s) as turn:
            try:
                r = _send(url, s.accept)
                turn["count"] = 1
                wait, refused = s.wait_asked(r), _refusal(r)
                if not refused and (r.status == 200 or s.is_empty(r)):
                    turn.update(wait=wait or 0.0, why="after an answer" if wait else "", strikes=0)
                    return r
                if refused and not wait:                     # no time given: a minute, then twice as long each time
                    wait = min(60.0 * 2 ** min(turn["strikes"], 6), 3600.0)
                    turn["strikes"] += 1
                transient = not wait and r.status in (500, 502, 503, 504)
                turn.update(wait=wait or (5.0 if transient else 0.0), why=refused or f"HTTP {r.status}")
                e = Unanswered(turn["why"], wait or None, transient)
            except Unanswered as x:
                e = x
        if not e.transient or not left:
            raise e
    raise AssertionError("unreachable")


# ---------------------------------------------------------------- the sources

class Source:
    """One source. An adapter supplies `build_url`, `parse`, `is_empty` and a pace; the rest is shared."""
    name = host = ""
    version = 1                        # raise it when `parse` changes, and old cache entries stop counting
    pace = 1.0                         # seconds from the end of one request to the start of the next
    daily = 0                          # requests a day, 0 for no limit of ours
    accept = "application/json"
    dates = "text"                     # `none`: the source cannot honour a cutoff at all
    joins = False                      # joins words with AND
    control: Query | None = None       # a query that must find `control_hit`
    control_hit = ""
    confirm_hits = False               # run the controls before believing a hit too, not only before "nothing found"
    scope = ""                         # what else decides the answer, for the cache key

    def check(self, q: Query) -> None:
        """Raise ValueError for a query this source cannot be asked."""

    def build_url(self, q: Query, cutoff: date | None) -> str:
        raise NotImplementedError

    def is_empty(self, r: Reply) -> bool:
        """The source SAYS it found nothing. Never true merely because nothing could be read."""
        raise NotImplementedError

    def parse(self, r: Reply, q: Query) -> tuple[list[Record], int | None]:
        raise NotImplementedError

    def wait_asked(self, r: Reply) -> float | None:
        """The wait this reply asks for, in seconds."""
        left = r.headers.get("x-ratelimit-remaining", "").strip()
        if r.status == 200 and left.isdigit() and int(left) > 0:
            return None                # Zenodo sends Retry-After with every good answer: when its window ends, not a pause
        v = r.headers.get("retry-after", "").strip()
        if v.isdigit():
            return float(v)
        try:
            if v:
                return max(0.0, email.utils.parsedate_to_datetime(v).timestamp() - time.time())
        except (TypeError, ValueError):
            pass
        reset = r.headers.get("x-ratelimit-reset", "").strip()       # GitHub: the second its window ends
        return max(1.0, float(reset) - time.time() + 1) if left == "0" and reset.isdigit() else None

    def controls(self) -> list[tuple[Query, str]]:
        return [(self.control, self.control_hit)] if self.control else []

    def joined(self, q: Query) -> int:
        return len(words(q.text)) if self.joins else 0

    def for_cutoff(self, rec: Record) -> Record:
        """The record without any text that may be younger than its date."""
        return rec

    def run(self, get, q: Query, cutoff: date | None) -> tuple[list[Record], int | None, list[str]]:
        r = get(self.build_url(q, cutoff))
        if self.is_empty(r):
            return [], 0, []
        records, total = self.parse(r, q)
        if not records:
            raise Unanswered("answered, but with nothing this adapter can read")
        return records, total, []


def _url(base: str, **params) -> str:
    return base + "?" + urllib.parse.urlencode({k: v for k, v in params.items() if v is not None}, quote_via=urllib.parse.quote)


class Arxiv(Source):
    """The API gives the LATEST title and abstract under the FIRST posting date: 2610.14127 reads 9 October with a title
    written on 1 November. So `text_date` is `updated`, and under a cutoff that is the date that counts.
    Its terms ask for 3 s between requests; at 3-4 s this machine was refused (429, no Retry-After) after a dozen."""
    name, host, pace, joins, accept = "arxiv", "export.arxiv.org", 5.0, True, "application/atom+xml"
    control, control_hit = Query('ti:"entropy formula for the Ricci flow"', limit=5), "math/0211159"
    RAW = re.compile(r"\b(?:ti|au|abs|co|jr|cat|rn|all):|\b(?:AND|OR|ANDNOT)\b")
    NS = {"a": "http://www.w3.org/2005/Atom", "o": "http://a9.com/-/spec/opensearch/1.1/"}

    def expression(self, text: str) -> str:
        if self.RAW.search(text):
            return text
        return " AND ".join(f'all:"{w}"' if re.search(r"\W", w) else f"all:{w}" for w in (x.strip('"') for x in words(text)))

    def joined(self, q):
        return len(re.findall(r"\bAND\b", self.expression(q.text))) + 1

    def check(self, q):
        if not self.expression(q.text):
            raise ValueError("no searchable word in the query")

    def build_url(self, q, cutoff):
        s = self.expression(q.text)
        if q.since or cutoff:
            last = (cutoff - timedelta(days=1)) if cutoff else _now().date()
            s = f"({s}) AND submittedDate:[{(q.since or date(1991, 1, 1)):%Y%m%d}0000 TO {last:%Y%m%d}2359]"
        return _url(f"https://{self.host}/api/query", search_query=s, start=0, max_results=q.limit, sortBy="relevance")

    def total(self, r) -> int | None:
        m = re.search(r"<opensearch:totalResults[^>]*>\s*(\d+)\s*<", r.body)
        return int(m.group(1)) if m else None

    def is_empty(self, r):             # an empty page with a positive total is a fault of the API, not an answer
        return r.status == 200 and self.total(r) == 0 and "<entry>" not in r.body

    def parse(self, r, q):
        out = []
        for e in ET.fromstring(r.body).findall("a:entry", self.NS):
            get = lambda tag: (e.findtext(f"a:{tag}", "", self.NS) or "").strip()
            if "api/errors" in get("id"):
                raise Unanswered("arXiv rejected the query")
            m = re.search(r"abs/(.+?)(v\d+)?$", get("id"))
            out.append(_record(self.name, m.group(1), get("title"), f"https://arxiv.org/abs/{m.group(1)}{m.group(2) or ''}",
                               authors=[a.findtext("a:name", "", self.NS) for a in e.findall("a:author", self.NS)],
                               dated=get("published")[:10], text_dated=get("updated")[:10], version=m.group(2), kind="preprint",
                               trust="preprint", text=get("summary")))
        return out, self.total(r)


class ZbMath(Source):
    """Older work, and arXiv too. "None found" is an HTTP 404 whose body says so; any other 404 is a failure. It gives a year
    only, and arXiv entries do not say which version's text they carry, so a cutoff drops those."""
    name, host, pace, joins = "zbmath", "api.zbmath.org", 1.5, True
    control, control_hit = Query("entropy formula Ricci flow", limit=10), "entropy formula for the Ricci flow"
    MASKED = "contents unavailable due to conflicting licenses"

    def build_url(self, q, cutoff):
        s = q.text if re.search(r"[|&]|\b[a-z]{2}:", q.text) else " ".join(words(q.text))
        if q.since:
            s += f" py:{q.since.year}-{_now().year}"
        return _url(f"https://{self.host}/v1/document/_search", search_string=s, page=0, results_per_page=q.limit)

    def is_empty(self, r):
        try:
            d = r.json()
            return d.get("result") in (None, []) and "no results found" in str((d.get("status") or {}).get("internal_code")).lower()
        except (ValueError, AttributeError):
            return False

    def parse(self, r, q):
        d, out = r.json(), []
        for w in d["result"]:
            links = {l.get("type"): l.get("identifier") for l in w.get("links") or []}
            title = str((w.get("title") or {}).get("title") or "")
            masked = self.MASKED in title
            if masked:                 # the title is withheld; the DOI still leads to it
                title = "(title withheld by zbMATH" + (f", DOI {links['doi']})" if links.get("doi") else ")")
            notes = [c for c in w.get("editorial_contributions") or [] if c.get("contribution_type") in ("summary", "review")]
            text = ("Review: " * (notes[0]["contribution_type"] == "review") + str(notes[0].get("text") or "")) if notes else ""
            pre = w.get("database") == "arXiv"
            out.append(_record(self.name, w.get("identifier") or w.get("id"), title, w.get("zbmath_url"),
                               authors=[a.get("name") for a in (w.get("contributors") or {}).get("authors") or []],
                               dated=str(w.get("year") or ""), text_dated="" if pre else None, kind="preprint" if pre else "paper",
                               trust="preprint" if pre else "reviewed", text="" if self.MASKED in text else text))
        return out, (d.get("status") or {}).get("nr_total_results")

    def for_cutoff(self, rec):         # a review is written after the paper, and nothing says when
        return replace(rec, text="") if rec.text.startswith("Review: ") else rec


class OpenAlex(Source):
    """Without a key every search costs a tenth of a cent of a shared $0.10 a day, so about 100 searches."""
    name, host, daily, dates = "openalex", "api.openalex.org", 95, "none"
    control = Query("entropy formula for the Ricci flow and its geometric applications", limit=10)
    control_hit = "entropy formula for the Ricci flow"

    def build_url(self, q, cutoff):
        f = ["primary_topic.field.id:26"] * q.math_only + [f"from_publication_date:{q.since}"] * bool(q.since)
        return _url(f"https://{self.host}/works", search=q.text, filter=",".join(f) or None, **{"per-page": q.limit},
                    select="id,title,publication_date,type,ids,primary_location,authorships,abstract_inverted_index")

    def wait_asked(self, r):
        if r.status == 200:
            return None
        try:
            return float(r.json()["retryAfter"])
        except (ValueError, KeyError, TypeError):
            return super().wait_asked(r)

    def is_empty(self, r):
        return r.status == 200 and r.json()["meta"]["count"] == 0

    def parse(self, r, q):
        d, out = r.json(), []
        for w in d["results"]:
            when = str(w.get("publication_date") or "")
            at = sorted((i, x) for x, idx in (w.get("abstract_inverted_index") or {}).items() for i in idx)
            pre = w.get("type") == "preprint"
            out.append(_record(self.name, str(w["id"]).rsplit("/", 1)[-1], w.get("title") or "(no title)",
                               (w.get("primary_location") or {}).get("landing_page_url") or w["id"],
                               authors=[(a.get("author") or {}).get("display_name") for a in w.get("authorships") or []],
                               dated=when[:4] if when.endswith("-01-01") else when,        # 1 January stands for "that year"
                               kind="preprint" if pre else "paper", trust="preprint" if pre else "reviewed",
                               text=" ".join(x for _, x in at)))
        return out, d["meta"].get("count")


class Crossref(Source):
    """Journal metadata. It ranks loosely and always returns something, and it holds no arXiv preprints, so it is no check of
    novelty."""
    name, host = "crossref", "api.crossref.org"

    def build_url(self, q, cutoff):
        return _url(f"https://{self.host}/works", **{"query.bibliographic": q.text}, rows=q.limit,
                    filter=f"from-pub-date:{q.since}" if q.since else None,
                    select="DOI,title,issued,container-title,type,author,abstract")

    def is_empty(self, r):
        return r.status == 200 and r.json()["message"]["total-results"] == 0

    def parse(self, r, q):
        m, out = r.json()["message"], []
        for w in m["items"]:
            pre = w.get("type") == "posted-content"
            title = html.unescape((w.get("title") or ["(no title)"])[0])
            out.append(_record(self.name, w["DOI"], title, f"https://doi.org/{w['DOI']}",
                               authors=[" ".join(x for x in (a.get("given"), a.get("family")) if x) for a in w.get("author") or []],
                               dated=_parts((w.get("issued") or {}).get("date-parts")), kind="preprint" if pre else "paper",
                               trust="preprint" if pre else "reviewed", text=_plain(w.get("abstract"))))
        return out, m.get("total-results")

    def for_cutoff(self, rec):         # by year only: the record may have been corrected within its year
        y = rec.year
        return replace(rec, first_public=_day(y), text_date=_day(y))


class MathOverflow(Source):
    """Questions, by creation and last edit. The poster's name is left out: the link credits them."""
    name, host, daily, SITE = "mathoverflow", "api.stackexchange.com", 290, "mathoverflow.net"
    control, control_hit = Query("examples of common false beliefs in mathematics", limit=10), "common false beliefs"

    def build_url(self, q, cutoff):
        at = lambda d: int(datetime(d.year, d.month, d.day, tzinfo=timezone.utc).timestamp())
        return _url(f"https://{self.host}/2.3/search/advanced", site=self.SITE, q=q.text, pagesize=q.limit, order="desc",
                    sort="relevance", filter="withbody", fromdate=at(q.since) if q.since else None,
                    todate=at(cutoff) if cutoff else None)

    def wait_asked(self, r):
        try:
            d = r.json()
            m = re.search(r"available in (\d+) seconds", str(d.get("error_message") or ""))
            return float(m.group(1)) if m else float(d["backoff"]) if d.get("backoff") else super().wait_asked(r)
        except (ValueError, AttributeError):
            return super().wait_asked(r)

    def is_empty(self, r):
        return r.status == 200 and r.json()["items"] == []

    def parse(self, r, q):
        iso = lambda t: datetime.fromtimestamp(t, timezone.utc).date().isoformat()
        return [_record(self.name, w["question_id"], html.unescape(w["title"]), w["link"], dated=iso(w["creation_date"]),
                        text_dated=iso(max(w["creation_date"], w.get("last_edit_date") or 0)), kind="post", trust="community",
                        text=_plain(w.get("body"))) for w in r.json()["items"]], None


class EuropePmc(Source):
    """Life-science papers and preprints, dated to the day. A preprint's text may be a later version's, so a cutoff drops it."""
    name, host, joins = "europepmc", "www.ebi.ac.uk", True
    control, control_hit = Query('DOI:"10.1038/171737a0"', limit=5), "Structure for Deoxyribose Nucleic Acid"

    def build_url(self, q, cutoff):
        s = q.text
        if q.since or cutoff:
            s = f"({s}) AND FIRST_PDATE:[{q.since or '1600-01-01'} TO {cutoff - timedelta(days=1) if cutoff else '3000-01-01'}]"
        return _url(f"https://{self.host}/europepmc/webservices/rest/search", query=s, format="json", resultType="core",
                    pageSize=q.limit)

    def is_empty(self, r):
        return r.status == 200 and r.json()["hitCount"] == 0

    def parse(self, r, q):
        d, out = r.json(), []
        for w in d["resultList"]["result"]:
            pre = w.get("source") == "PPR"
            when = str(w.get("firstPublicationDate") or w.get("pubYear") or "")
            url = f"https://doi.org/{w['doi']}" if w.get("doi") else f"https://europepmc.org/article/{w['source']}/{w['id']}"
            out.append(_record(self.name, f"{w['source']}:{w['id']}", _plain(w.get("title")) or "(no title)", url,
                               authors=str(w.get("authorString") or "").rstrip(".").split(", "), dated=when,
                               text_dated="" if pre else None, kind="preprint" if pre else "paper",
                               trust="preprint" if pre else "reviewed", text=_plain(w.get("abstractText"))))
        return out, d.get("hitCount")


class DataCite(Source):
    """Datasets and certificates (Zenodo and others). Much of it is self-published: leads, not results."""
    name, host, joins = "datacite", "api.datacite.org", True
    control, control_hit = Query("Boolean Pythagorean triples", limit=10), "Pythagorean"

    def build_url(self, q, cutoff):
        s = q.text if re.search(r"\b(?:AND|OR)\b|\w:", q.text) else " AND ".join(words(q.text))
        if q.since:
            s = f"({s}) AND publicationYear:[{q.since.year} TO *]"
        return _url(f"https://{self.host}/dois", query=s, **{"page[size]": q.limit, "disable-facets": "true"})

    def is_empty(self, r):
        return r.status == 200 and r.json()["meta"]["total"] == 0

    def parse(self, r, q):
        d, out = r.json(), []
        for w in d["data"]:
            a = w["attributes"]
            data = str((a.get("types") or {}).get("resourceTypeGeneral")) in ("Dataset", "Software")
            out.append(_record(self.name, a["doi"], ((a.get("titles") or [{}])[0] or {}).get("title") or "(no title)",
                               f"https://doi.org/{a['doi']}", authors=[c.get("name") for c in a.get("creators") or []],
                               dated=str(a.get("publicationYear") or ""), version=a.get("version"),
                               kind="dataset" if data else "paper", trust="self-published",
                               text=" ".join(_plain(x.get("description")) for x in (a.get("descriptions") or [])[:1])))
        return out, d["meta"].get("total")


class GithubIssues(Source):
    """Claims posted as issues in the public REGISTRIES. Two solutions there (physics-commons #4425 and #6864) decided a question on
    2026-12-25 that no paper index answered. Everything in them is self-published, whatever a registry's labels say.
    GitHub leaves out a registry it cannot search (renamed, closed) without a word as long as one other is there, so each must
    be seen before any answer is believed, a hit included. Ten searches a minute without a login.
    `text_date` is the last change of any kind, comments too, because nothing says when the text itself was edited."""
    name, host, pace, joins, accept = "github-issues", "api.github.com", 6.5, True, "application/vnd.github+json"
    control, confirm_hits = Query("problem", limit=5), True

    @property
    def scope(self):
        return ",".join(REGISTRIES)

    def controls(self):
        return [(Query(f"repo:{r}", limit=1), r) for r in REGISTRIES]

    def check(self, q):
        if not REGISTRIES or not words(q.text):
            raise ValueError("no registry to search, or no searchable word in the query")

    def build_url(self, q, cutoff):
        s = q.text if re.search(r"\brepo:", q.text) else " ".join(words(q.text) + [f"repo:{r}" for r in REGISTRIES])
        if q.since or cutoff:
            s += f" created:{q.since or '2008-01-01'}..{cutoff - timedelta(days=1) if cutoff else _now().date()}"
        return _url(f"https://{self.host}/search/issues", q=s, per_page=q.limit)

    def is_empty(self, r):
        return r.status == 200 and r.json()["total_count"] == 0 and not r.json().get("incomplete_results")

    def parse(self, r, q):
        d, out = r.json(), []
        if d.get("incomplete_results"):
            raise Unanswered("the search ran out of time, so its list is partial")
        for w in d["items"]:           # the poster's name is left out: the link credits them
            labels = ", ".join(str(l.get("name")) for l in w.get("labels") or []) or "none"
            repo = w["repository_url"].split("/repos/")[1]
            out.append(_record(self.name, f"{repo}#{w['number']}", w.get("title") or "(no title)", w["html_url"],
                               dated=w["created_at"][:10], text_dated=w["updated_at"][:10], kind="post", trust="self-published",
                               text=f"State: {w.get('state')}. Labels: {labels}.\n{w.get('body') or ''}"))
        return out, d["total_count"]


class GithubRepos(Source):
    """Repositories by topic. Two of four open questions picked on 2026-12-25 had already been claimed in a repository of their
    own, with no paper and no issue. GitHub looks in the name, the description and the topics; READMEs are left out because a
    search in them returns the most popular programs instead (13,917 for "binary trace entropy", against 2). A repository that
    describes itself in other words is missed: ask with several short topics. `text_date` is the last push or change."""
    name, host, pace, joins, accept = "github-repos", "api.github.com", 6.5, True, "application/vnd.github+json"
    control, control_hit = Query("repo:leanprover-community/mathlib4", limit=5), "mathlib4"

    def check(self, q):
        if not words(q.text):
            raise ValueError("no searchable word in the query")

    def build_url(self, q, cutoff):
        s = q.text if re.search(r"\brepo:", q.text) else " ".join(words(q.text))
        if q.since or cutoff:
            s += f" created:{q.since or '2008-01-01'}..{cutoff - timedelta(days=1) if cutoff else _now().date()}"
        return _url(f"https://{self.host}/search/repositories", q=s, per_page=q.limit)

    def is_empty(self, r):
        return r.status == 200 and r.json()["total_count"] == 0 and not r.json().get("incomplete_results")

    def parse(self, r, q):
        d, out = r.json(), []
        if d.get("incomplete_results"):
            raise Unanswered("the search ran out of time, so its list is partial")
        for w in d["items"]:           # the owner is named by the link alone
            out.append(_record(self.name, w["full_name"], w.get("description") or w["full_name"].split("/")[1], w["html_url"],
                               dated=w["created_at"][:10], text_dated=max(w["pushed_at"] or "", w["updated_at"])[:10], kind="post",
                               trust="self-published", text=f"Repository {w['full_name'].split('/')[1]}. Topics: "
                                                            f"{', '.join(w.get('topics') or []) or 'none'}.\n{w.get('description') or ''}"))
        return out, d["total_count"]


class GithubReadme(Source):
    """One repository's README, whole, asked as "owner/name". A table's README says what its authors tried and did not find,
    and on 2026-12-27 that was the cheapest target there was: of four cells one package named as "not found" on #854, all
    four fell to a different search within a minute. A page is context, not a hit."""
    name, host, pace, dates, accept = "github-readme", "api.github.com", 6.5, "none", "application/vnd.github.raw"
    control, control_hit = Query("leanprover-community/mathlib4"), "mathlib4"

    def check(self, q):
        if not re.fullmatch(r"[\w.-]+/[\w.-]+", q.text):
            raise ValueError(f"github-readme takes owner/name, not {q.text!r}")

    def build_url(self, q, cutoff):
        return f"https://{self.host}/repos/{urllib.parse.quote(q.text, safe='/')}/readme"

    def is_empty(self, r):
        return r.status == 404         # GitHub's own answer: no README there

    def parse(self, r, q):
        if re.match(r"\s*[{\[]", r.body) and '"message"' in r.body[:200]:
            raise Unanswered("an API message, not a README")
        return [_record(self.name, q.text, q.text, f"https://github.com/{q.text}", kind="page", trust="self-published",
                        text=r.body, full_text=True, room=200_000)], None


class Zenodo(Source):
    """Deposits anyone can make: preprints, certificates, "disproof packages". Self-published, whatever they call themselves.
    A malformed query is not an error there: "(Riesz AND" came back as the whole catalogue, 5,007,834 records. The publication
    date is the depositor's own word, so `text_date` is the record's last change. 30 searches a minute, 25 records each."""
    name, host, pace, joins = "zenodo", "zenodo.org", 2.1, True
    control, control_hit = Query("title:sagemath", limit=5), "sagemath"
    WHOLE = 1_000_000

    def build_url(self, q, cutoff):
        s = q.text
        if not re.search(r"\b(?:AND|OR|NOT)\b|\w:", s):
            s = " AND ".join(f'"{w}"' if re.search(r"\W", w) else w for w in (x.strip('"') for x in words(s)))
        if q.since or cutoff:
            s = f"({s}) AND created:[{q.since or '*'} TO {cutoff - timedelta(days=1) if cutoff else '*'}]"
        # a search shows only the newest version of a deposit; one made before the cutoff may be an older one
        return _url(f"https://{self.host}/api/records", q=s, size=min(q.limit, 25), all_versions="true" if cutoff else None)

    def check(self, q):
        if not words(q.text):
            raise ValueError("no searchable word in the query")

    def is_empty(self, r):
        return r.status == 200 and r.json()["hits"]["total"] == 0

    def parse(self, r, q):
        d, out = r.json()["hits"], []
        if d["total"] > self.WHOLE:
            raise Unanswered("the query was dropped: the answer is the whole catalogue")
        for w in d["hits"]:
            m = w["metadata"]
            data = (m.get("resource_type") or {}).get("type") in ("dataset", "software")
            out.append(_record(self.name, w["id"], m.get("title") or "(no title)", f"https://zenodo.org/records/{w['id']}",
                               authors=[c.get("name") for c in m.get("creators") or []], dated=m.get("publication_date") or "",
                               text_dated=max(w["created"], w["modified"])[:10], version=m.get("version"),
                               kind="dataset" if data else "preprint", trust="self-published", text=_plain(m.get("description"))))
        return out, d["total"]


NO_LINKED = "nobody said which sequences are linked, so no b-file was read"


class Oeis(Source):
    """By value, by id, by words, or one b-file. A search by value reads only the terms printed in the entry, so with `linked`
    sequences their b-files are read too: A061092 holds 236095669213173029858482887082853 there and nowhere else."""
    name, host, pace, dates = "oeis", "oeis.org", 1.5, "none"
    control, control_hit = Query("64750853277599"), "A082449"
    VALUE = re.compile(r"-?\d+(?:\s*,\s*-?\d+)*")

    def is_value(self, text: str) -> bool:
        return bool(self.VALUE.fullmatch(text))

    def check(self, q):
        for a in (q.linked or ()) + ((q.text[6:].strip(),) if q.text.lower().startswith("bfile:") else ()):
            if not re.fullmatch(r"A\d{6,7}", a):
                raise ValueError(f"not an OEIS sequence: {a!r}")

    def build_url(self, q, cutoff):
        t = q.text.replace(" ", "") if self.is_value(q.text) else f"id:{q.text}" if re.fullmatch(r"A\d{6,7}", q.text) else q.text
        return _url(f"https://{self.host}/search", q=t, fmt="json")

    def is_empty(self, r):             # null: nothing listed
        return r.status == 200 and (r.body.strip() == "null" or (isinstance(r.json(), dict) and r.json().get("count") == 0))

    def parse(self, r, q):
        d, out = r.json(), []
        value = q.text.lstrip("-") if self.is_value(q.text) and "," not in q.text else ""
        for e in d if isinstance(d, list) else d.get("results") or []:
            terms = [t.strip() for t in str(e.get("data") or "").split(",") if t.strip()]
            off, a = int(str(e.get("offset") or "0").split(",")[0] or 0), f"A{int(e['number']):06d}"
            more = " The entry wants more terms." if "more" in str(e.get("keyword")).split(",") else ""
            where = ""
            if value:
                i = next((k for k, t in enumerate(terms) if t.lstrip("-") == value), None)
                where = (f"{value} is mentioned in the entry, not among its terms. " if i is None else
                         f"{value} is its term a({i + off}), {'the LAST' if i == len(terms) - 1 else 'not the last'} listed. ")
            out.append(_record(self.name, a, e.get("name"), f"https://oeis.org/{a}",
                               authors=re.findall(r"_([^_]+)_", str(e.get("author") or "")), kind="sequence", trust="data",
                               text=f"{where}{len(terms)} terms listed from a({off}).{more} Keywords: {e.get('keyword')}. "
                                    f"Last changed {str(e.get('time') or '')[:10]}. Terms: {', '.join(terms)}"))
        return out, None               # an entry's terms are added over the years, so its own date would mislead

    def bfile_url(self, a: str) -> str:
        return f"https://{self.host}/{a}/b{a[1:]}.txt"

    def bfile(self, get, a: str) -> list[tuple[int, str]]:
        rows = [l.split("#")[0].split() for l in get(self.bfile_url(a)).body.splitlines()]
        pairs = [(int(x[0]), x[1]) for x in rows if len(x) >= 2 and re.fullmatch(r"-?\d+", x[0]) and re.fullmatch(r"-?\d+", x[1])]
        if not pairs:
            raise Unanswered(f"the b-file of {a} could not be read")
        return pairs

    def run(self, get, q, cutoff):
        if q.text.lower().startswith("bfile:"):
            a = q.text[6:].strip()
            rows = self.bfile(get, a)
            text = "\n".join(f"{i} {v}" for i, v in rows)
            return [_record(self.name, a, f"b-file of {a}, a({rows[0][0]}) to a({rows[-1][0]})", self.bfile_url(a), kind="sequence",
                            trust="data", text=text, full_text=len(text) < 2_000_000, room=2_000_000)], len(rows), []
        r = get(self.build_url(q, cutoff))
        records, notes = ([], []) if self.is_empty(r) else (self.parse(r, q)[0], [])
        if not records and not self.is_empty(r):
            raise Unanswered("answered, but with nothing this adapter can read")
        value = q.text.lstrip("-")
        if value.isdigit() and not any("is its term a(" in x.text for x in records):
            for a in q.linked or ():   # an unread b-file is an unanswered question, so a failure here fails the lookup
                rows = self.bfile(get, a)
                hit = next((i for i, v in rows if v.lstrip("-") == value), None)
                notes.append(f"b-file of {a} read to a({rows[-1][0]}): {'found' if hit is not None else 'not there'}")
                if hit is not None:
                    text = f"{value} is its term a({hit}), listed in the b-file and not in the entry itself."
                    records.append(_record(self.name, a, f"{a}, in its b-file only", self.bfile_url(a), kind="sequence",
                                           trust="data", text=text))
            if q.linked is None:
                notes.append(NO_LINKED)
        return records, None if records else 0, notes


class ErdosPage(Source):
    """A problem's page or its forum thread on erdosproblems.com, whole. A page is context, not a hit: `coverage` does not
    count it as something found."""
    host, dates, accept = "www.erdosproblems.com", "none", "text/html"

    def __init__(self, name: str, path: str):
        self.name, self.path = name, path

    def check(self, q):
        if not re.fullmatch(r"#?\d{1,5}", q.text):
            raise ValueError(f"{self.name} takes a problem number, not {q.text!r}")

    def build_url(self, q, cutoff):
        return f"https://{self.host}{self.path.format(n=int(q.text.lstrip('#')))}"

    def is_empty(self, r):
        return False

    def run(self, get, q, cutoff):
        def shows(url):                # an error page or a login page with status 200 is not this problem's page
            r, n = get(url), int(q.text.lstrip("#"))
            if not re.search(rf"#{n}(?!\d)", _plain(r.body)):
                raise Unanswered(f"the page does not show problem {n}")
            return r
        return super().run(shows, q, cutoff)

    def parse(self, r, q):
        n = int(q.text.lstrip("#"))
        return [_record(self.name, n, f"Erdős problem {n}", self.build_url(q, None), kind="page", trust="community",
                        text=_plain(r.body), full_text=True, room=200_000)], None


class ErdosClaims(ErdosPage):
    """The proof claims posted for a problem. #769's two were here and in no other source."""
    control, control_hit = Query("769"), "problem 769"
    COUNT = re.compile(r"There (?:are|is) (\d+) proof claims?")
    NONE = "No proof claims have been submitted yet"

    def is_empty(self, r):
        return r.status == 200 and self.NONE in r.body and not self.COUNT.search(_plain(r.body))

    def parse(self, r, q):
        n, m = int(q.text.lstrip("#")), self.COUNT.search(_plain(r.body))
        if not m:
            raise Unanswered("the page says neither how many proof claims there are nor that there are none")
        url, out = self.build_url(q, None), []
        for cid, part in re.findall(r'(?s)<article[^>]*?id="proof-claim-(\d+)".*?>(.*?)</article>', r.body):
            t = _plain(part)
            when = re.search(r"Submitted (\d{4}-\d\d-\d\d)", t)
            who = re.search(r"claimed by\s+([^\n(.]+)", t)
            out.append(_record(self.name, f"{n}/{cid}", f"Proof claim {cid} on problem {n}", f"{url}#proof-claim-{cid}",
                               authors=[who.group(1)] if who else [], dated=when.group(1) if when else "", kind="claim",
                               trust="self-published", text=t.split("Submitted 2")[0]))
        if not out:                    # a new layout must not hide that claims exist
            out = [_record(self.name, n, f"{m.group(1)} proof claim(s) on problem {n}, layout not read", url, kind="claim",
                           trust="self-published")]
        return out, int(m.group(1))


class Sitemap(Source):
    """A site with no search of its own, read through its sitemap. On 2026-12-27 the Collatz frontier (a lambda_k table, a
    Lean-checked positive-density claim) sat on two such sites, which no other source here reaches.
    - A hit is a page whose ADDRESS carries the query's words. A page named in other words is missed, so ask with the problem's
      own name. All that is known of a hit is its address, plus the site's last change when it gives one: read the page.
    - Ranked: the pages with more of the words first, then the most recently changed. `total` counts every page that matched.
    - The page list is fetched once a day for all queries (`SITEMAP_AGE`), not once per query. A list that cannot be read is
      a failure, never an empty answer. Profile pages are never read (`keep`): they are about people."""
    dates, accept, pace = "none", "application/xml", 2.0
    SITE_WORDS = frozenset("www com ai org html htm xml index problems problem papers paper research proofs proof artifact "
                           "formalizations collaboration advances open".split())

    def __init__(self, name: str, host: str, keep: str, control_word: str):
        self.name, self.host, self.keep = name, host, re.compile(keep)
        self.control, self.control_hit = Query(control_word, limit=5), control_word

    def check(self, q):
        if not self.terms(q.text):
            raise ValueError("no searchable word in the query")

    def build_url(self, q, cutoff):
        return f"https://{self.host}/sitemap.xml"

    def is_empty(self, r):
        return False

    @classmethod
    def terms(cls, text: str) -> list[str]:
        ws = [w.lower().strip('"') for w in words(text) if w.lower().strip('"') not in VAGUE]
        return list(dict.fromkeys(t for w in ws for t in re.split(r"[\s\-–/_]+", w) if len(t) >= 3 and t not in STOP))

    @classmethod
    def tokens(cls, url: str) -> list[str]:
        path = urllib.parse.urlsplit(url).path.lower()
        return [t for t in re.split(r"[/\-_.]+", path) if len(t) >= 3 and not t.isdigit() and t not in cls.SITE_WORDS]

    @staticmethod
    def same(term: str, token: str) -> bool:
        return term == token or min(len(term), len(token)) >= 4 and (token.startswith(term) or term.startswith(token))

    def _locs(self, body: str) -> tuple[str, list[tuple[str, str]]]:
        root = ET.fromstring(body.encode("utf-8"))
        bare = lambda e: e.tag.rsplit("}", 1)[-1]
        out = []
        for e in root:
            loc = next((c.text or "" for c in e if bare(c) == "loc"), "").strip()
            mod = next((c.text or "" for c in e if bare(c) == "lastmod"), "").strip()[:10]
            if loc.startswith(f"https://{self.host}/"):
                out.append((loc, mod))
        return bare(root), out

    def pages(self, get) -> list[tuple[str, str]]:
        f = STATE / "sitemaps" / f"{self.name}.json"
        old = _load(f) or {}
        if old.get("version") == self.version and 0 <= time.time() - _num(old.get("at")) < SITEMAP_AGE.total_seconds() \
                and old.get("pages"):
            return [tuple(p) for p in old["pages"]]
        kind, locs = self._locs(get(self.build_url(None, None)).body)
        if kind == "sitemapindex":
            subs, locs = [l for l, _ in locs if self.keep.search(l)], []
            if not subs:
                raise Unanswered("the sitemap index lists none of the parts this adapter reads")
            for sub in subs:
                part, more = self._locs(get(sub).body)
                if part != "urlset":
                    raise Unanswered("a part of the sitemap index is not a list of pages")
                locs += more
        elif kind != "urlset":
            raise Unanswered("the sitemap is neither a list of pages nor an index of lists")
        locs = [(l, m) for l, m in locs if self.keep.search(l)]
        if not locs:
            raise Unanswered("the sitemap lists no page this adapter reads")
        with contextlib.suppress(OSError):
            _save(f, {"version": self.version, "at": time.time(), "pages": locs})
        return locs

    def run(self, get, q, cutoff):
        terms, hits = self.terms(q.text), []
        for loc, mod in self.pages(get):
            toks = self.tokens(loc)
            n = sum(any(self.same(t, w) for w in toks) for t in terms)
            if n:
                hits.append((n, mod, loc))
        if not hits:
            return [], 0, []
        hits.sort(key=lambda h: h[2])
        hits.sort(key=lambda h: h[1], reverse=True)          # newest first ...
        hits.sort(key=lambda h: -h[0])                       # ... within the pages that carry the most words
        out = []
        for n, mod, loc in hits[:q.limit]:
            path = urllib.parse.urlsplit(loc).path.strip("/")
            out.append(_record(self.name, path, f"{self.host}: " + path.replace("/", " / ").replace("-", " "), loc,
                               text_dated=mod, kind="claim", trust="self-published",
                               text=f"Address only, page not read. {n} of {len(terms)} query words in the address. "
                                    f"Last change by the site's own account: {mod or 'not given'}."))
        return out, len(hits), []


SOURCES: dict[str, Source] = {s.name: s for s in (
    Arxiv(), ZbMath(), OpenAlex(), Oeis(), Crossref(), MathOverflow(), EuropePmc(), DataCite(), GithubIssues(), GithubRepos(),
    GithubReadme(), Zenodo(),
    ErdosClaims("erdos-claims", "/forum/thread/{n}/proof-claims"), ErdosPage("erdos-page", "/{n}"),
    ErdosPage("erdos-thread", "/forum/thread/{n}"),
    # robots.txt of both allowed every content page on 2026-12-27. Agent profiles (rstation /agents/) are never read.
    Sitemap("rstation", "rstation.ai", r"/sitemaps/(?:papers|problems|posts)/|/problems/", "collatz"),
    Sitemap("proofatlas", "proofatlas.ai", r"proofatlas\.ai/(?:research|formalizations|advances|open-problems|collaboration|proofs)/",
            "collatz"))}


# ---------------------------------------------------------------- ask

def ask(source: str, query, *, cutoff: date | None = None, max_age: timedelta = MAX_AGE) -> Answer:
    """Ask one source one question. Network trouble comes back as a `failed` Answer; only a misuse (an unknown source, a
    malformed query) raises. `cutoff` is exclusive: no record may carry text written on or after it."""
    if source not in SOURCES:
        raise ValueError(f"no adapter for {source!r}; there is one for {', '.join(SOURCES)}")
    s, q = SOURCES[source], as_query(query)
    s.check(q)
    cutoff = cutoff.date() if isinstance(cutoff, datetime) else cutoff
    if cutoff and s.dates == "none":
        return Answer(s.name, str(q), "refused", _now(), error="this source cannot say what its text was before a cutoff",
                      cutoff=cutoff, joined=s.joined(q))
    f = _cache_file(s, q, cutoff)
    old = _cached(f, s, q, cutoff)
    if old is not None and _now() - old.fetched_at < (max_age if old.status == "ok" else min(max_age, EMPTY_AGE)):
        return old
    got = _fetch(s, q, cutoff)
    if got.status == "empty" or got.status == "ok" and s.confirm_hits:
        got = _confirm(s, got)
    if got.status in ("ok", "empty"):
        with contextlib.suppress(OSError):       # the answer stands even when it cannot be kept
            _save(f, _entry(s, q, got))
        return got
    if got.status == "refused" or old is None:
        return got
    if old.status == "ok":
        return replace(old, stale=True, error=f"refresh failed: {got.error}", retry_after=got.retry_after)
    return replace(got, stale=True, notes=got.notes + (f"the last answer, of {old.searched_on}, was empty and has expired",))


def _fetch(s: Source, q: Query, cutoff: date | None) -> Answer:
    base = Answer(s.name, str(q), "empty", _now(), joined=s.joined(q), cutoff=cutoff)
    try:
        records, total, notes = s.run(lambda url: _get(s, url), q, cutoff)
    except Unanswered as e:
        return replace(base, status="failed", error=str(e), retry_after=e.retry_after)
    except Exception as e:                       # noqa: BLE001 - whatever broke, the source has not answered
        return replace(base, status="failed", error=f"the reply could not be read ({type(e).__name__})")
    kept, dropped, notes = [], [], list(notes)
    for r in records:
        r = s.for_cutoff(r) if cutoff else r
        if not cutoff or (r.text_date and r.text_date < cutoff and (r.first_public is None or r.first_public < cutoff)):
            kept.append(r)
        elif (_day(r.dated, last=False) or date.min) < cutoff:       # it may have existed then, in other words
            dropped.append(r)
            notes.append(f"dropped {r.ref}: first public {r.dated or 'at an unknown date'}, its text is dated "
                         f"{r.text_date or 'not at all'}, and the cutoff is {cutoff}")
    base = replace(base, fetched_at=_now(), total=total, notes=tuple(notes))
    if kept:
        return replace(base, status="ok", _records=tuple(kept))
    if dropped:
        return replace(base, status="refused", error=f"all {len(dropped)} record(s) carry text that may be younger than the cutoff")
    return base


def _found(hit: str, a: Answer) -> bool:
    return any(hit.lower() in f"{r.id} {r.title}".lower() for r in a._records)


def _confirm(s: Source, a: Answer) -> Answer:
    """Believe the answer only from a source that still finds what it must hold. A source that answers but no longer searches
    looks exactly like an empty one."""
    f = STATE / "control" / f"{s.name}.json"
    for q, hit in s.controls():
        label = hit.rsplit("/", 1)[-1]           # errors are logged, and the owner of a registry may be a person
        known = _load(f) or {}
        st = known.get(hit) if isinstance(known.get(hit), dict) else {}
        age = time.time() - _num(st.get("at"))
        if st.get("version") != s.version or not 0 <= age < (CONTROL_AGE if st.get("ok") is True else CONTROL_RETRY).total_seconds():
            got = _fetch(s, q, None)
            if got.status == "failed":
                return replace(a, status="failed", _records=(), retry_after=got.retry_after,
                               error=f"unconfirmed: the control query failed: {got.error} ({label})")
            st = {"version": s.version, "at": time.time(), "ok": _found(hit, got)}
            with contextlib.suppress(OSError):
                _save(f, {**known, hit: st})
        if st["ok"] is not True:
            return replace(a, status="failed", _records=(),
                           error=f"unconfirmed: it misses {label!r}, which it holds, so its search is not working")
    return a


# ---------------------------------------------------------------- the cache

def _key(s: Source, q: Query, cutoff: date | None) -> dict:
    return {"source": s.name, "version": s.version, "scope": s.scope, "cutoff": str(cutoff or ""),
            "query": {k: str(v) for k, v in asdict(q).items()}}


def _cache_file(s: Source, q: Query, cutoff: date | None) -> Path:
    h = hashlib.sha256(json.dumps(_key(s, q, cutoff), sort_keys=True).encode()).hexdigest()
    return STATE / "cache" / s.name / f"{h[:32]}.json"


def _entry(s: Source, q: Query, a: Answer) -> dict:
    plain = lambda r: {k: v.isoformat() if isinstance(v, date) else v for k, v in asdict(r).items()}
    return {"key": _key(s, q, a.cutoff), "status": a.status, "fetched_at": a.fetched_at.isoformat(), "total": a.total,
            "notes": list(a.notes), "records": [plain(r) for r in a._records]}


def _cached(f: Path, s: Source, q: Query, cutoff: date | None) -> Answer | None:
    """The entry on disk, or None. A damaged, foreign or future-dated file is no entry."""
    d = _load(f)
    try:
        if not d or d["key"] != _key(s, q, cutoff) or d["status"] not in ("ok", "empty"):
            return None
        at = datetime.fromisoformat(d["fetched_at"])
        if at > _now() + timedelta(minutes=5):
            return None
        day = lambda v: date.fromisoformat(v) if v else None
        recs = tuple(Record(**{**r, "authors": tuple(r["authors"]), "first_public": day(r["first_public"]),
                               "text_date": day(r["text_date"])}) for r in d["records"])
        return Answer(s.name, str(q), d["status"], at, from_cache=True, total=d["total"], notes=tuple(d["notes"]),
                      joined=s.joined(q), cutoff=cutoff, _records=recs)
    except (KeyError, TypeError, ValueError, AttributeError):
        return None


# ---------------------------------------------------------------- many queries, and what they add up to

def sweep(queries, sources=("arxiv", "zbmath", "openalex"), *, since: date | None = None, limit: int = 25,
          math_only: bool = False, cutoff: date | None = None, max_age: timedelta = MAX_AGE) -> list[Answer]:
    """Every query to every source, the sources side by side. Sources that join words get each query in pieces they can answer
    (`split_query`). A source that fails twice running is not asked the rest, and those answers say so."""
    def one(name: str) -> list[Answer]:
        s, out, bad = SOURCES[name], [], 0
        texts = [p for q in queries for p in (split_query(q) if s.joins else [q])]
        for t in dict.fromkeys(" ".join(str(t).split()) for t in texts):
            if not t:
                continue
            q = Query(t, since=since, limit=limit, math_only=math_only)
            if bad >= 2:
                out.append(Answer(name, str(q), "failed", _now(), error="not asked: this source had just failed twice running"))
                continue
            out.append(ask(name, q, cutoff=cutoff, max_age=max_age))
            bad = bad + 1 if out[-1].status == "failed" else 0
        return out
    with ThreadPoolExecutor(max(1, len(sources))) as ex:
        return [a for part in ex.map(one, sources) for a in part]


def works(answers) -> list[dict]:
    """The records of the answers that have any, one entry per title, best-ranked first across sources, so a list cut to
    its first 24 still holds every source's top hits. A caller that reads this must also read `tally` or `coverage`."""
    lists = [[r for r in a.records if r.kind != "page"] for a in answers if a.status == "ok"]
    out: dict[str, dict] = {}
    for rank in range(max(map(len, lists), default=0)):
        for r in (l[rank] for l in lists if rank < len(l)):
            w = out.setdefault(re.sub(r"\W+", " ", r.title).strip().lower() or r.id, {
                "title": r.title, "year": r.year, "abstract": "", "url": r.url, "source": r.source, "trust": r.trust,
                "version": r.version})
            w["abstract"] = w["abstract"] or r.text
    return list(out.values())


def tally(answers) -> dict:
    """Per source, how many queries ended how, and why any failed. Safe to log: no queries, titles or names."""
    out: dict[str, dict] = {}
    for a in answers:
        t = out.setdefault(a.source, {"ok": 0, "empty": 0, "failed": 0, "refused": 0, "stale": 0, "errors": []})
        t[a.status] += 1
        t["stale"] += a.stale
        if a.error and a.error not in t["errors"]:
            t["errors"].append(a.error)
    return out


# What must have answered before absence means anything (r1-evidence.md 5.4). A tuple is a choice: any one of them. Names that
# are not in SOURCES have no adapter; the caller hands those lookups in through `manual`.
PAGE = ("problem-page", "erdos-page")
# Where machine-made results appear first, and often only. Required for theorems too since 2026-12-25: three of the four open
# questions one agent chose that day had been claimed there days before, and a search by paper number missed all three.
# rstation and proofatlas joined on 2026-12-27: the Collatz frontier of that month was on them and nowhere else searched here.
OPEN_CLAIMS = ("github-issues", "github-repos", "zenodo", "rstation", "proofatlas")
REQUIRED: dict[str, tuple] = {
    "theorem": ("arxiv", "zbmath", PAGE, *OPEN_CLAIMS),
    "value": ("arxiv", "zbmath", PAGE, "oeis"),                         # OEIS asked BY VALUE, linked b-files included
    "listed": ("arxiv", "zbmath", PAGE, ("erdos-claims", "list-claims"), "list-database"),
    "formal": ("arxiv", "zbmath", PAGE, "mathlib", "formal-conjectures", "zulip"),
    "physics": ("arxiv", "zbmath", PAGE, *OPEN_CLAIMS),                 # a theorem in mathematical physics
    "record": ("arxiv", "zbmath", PAGE, *OPEN_CLAIMS),                  # a best known value, bound or construction by computer
    "logic": ("arxiv", "zbmath", "datacite", *OPEN_CLAIMS),
    "science": (("europepmc", "arxiv"), ("pdb", "uniprot", "chembl", "pubchem")),
}


@dataclass(frozen=True)
class Coverage:
    """`ok`: every required source answered, and there are records that someone must read. `not-found`: every one answered and
    none has anything. `unchecked`: the sources in `missing` did not answer, so absence is not established."""
    kinds: tuple[str, ...]
    verdict: str
    missing: tuple[str, ...]
    why: dict
    answered: dict                       # source -> how many different queries it answered
    leads: tuple[str, ...] = ()          # not required here, and with self-published hits: to be read, never cited as results
    aside: dict = field(default_factory=dict)      # not required here, asked, and not answered: source -> why
    # source -> (records returned, records the source says it holds), summed over the queries that came back cut short. A claim can sit
    # past the first page: on 2026-12-25 a scout called a question open after reading 12 of 22 Zenodo hits; the answer was hit 19.
    cut: dict = field(default_factory=dict)

    def __bool__(self):
        raise TypeError("test .verdict or .complete, never truthiness")

    @property
    def complete(self) -> bool:
        return self.verdict != "unchecked"

    def line(self) -> str:
        yes = ", ".join(f"{s} ({n})" for s, n in self.answered.items()) or "nothing"
        no = "; ".join(f"{s}: {self.why[s]}" for s in self.missing)
        aside = "; ".join(f"{s}: {w}" for s, w in self.aside.items())
        return (f"{self.verdict}: answered: {yes}" + (f". NOT answered: {no}" if no else "")
                + (f". Self-published leads to read: {', '.join(self.leads)}" if self.leads else "")
                + (f". Not required, not answered: {aside}" if aside else "")
                + (". Only part of the hits came back, so narrow the query or read further before calling anything absent: "
                   + ", ".join(f"{s} {n} of {t}" for s, (n, t) in self.cut.items()) if self.cut else ""))


def _kinds(kind) -> tuple[str, ...]:
    kinds = (kind,) if isinstance(kind, str) else tuple(kind)
    if not kinds or not set(kinds) <= set(REQUIRED):
        raise ValueError(f"kinds of claim are {', '.join(REQUIRED)}; got {kind!r}")
    return kinds


def word_sources(kind) -> tuple[str, ...]:
    """The sources to `sweep` for this kind of claim: every required one that searches by words, and OpenAlex beside them.
    OEIS, a problem's own pages and whatever `manual` hands in are asked separately."""
    need = [n for k in _kinds(kind) for r in REQUIRED[k] for n in ((r,) if isinstance(r, str) else r)]
    by_words = {n for n, s in SOURCES.items() if n != "oeis" and not isinstance(s, ErdosPage)}
    return tuple(dict.fromkeys(n for n in [*need, "openalex"] if n in by_words))


def coverage(answers, kind, *, also=()) -> Coverage:
    """Whether the required sources for this kind of claim answered. `kind`: a key of REQUIRED, or several (an integer value
    for a listed problem is ("value", "listed")). `also`: further sources this check must have, such as a web search handed in
    through `manual`. It never says "new": that is for a person."""
    answers, kinds = list(answers), _kinds(kind)
    need = list(dict.fromkeys([r for k in kinds for r in REQUIRED[k]] + list(also)))
    by: dict[str, dict[str, list[Answer]]] = {}
    for a in answers:
        by.setdefault(a.source, {}).setdefault(a.query, []).append(a)
    state = {s: _source_state(s, qs, "value" in kinds) for s, qs in by.items()}
    missing, why = [], {}
    for r in need:
        names = (r,) if isinstance(r, str) else r
        if not any(state.get(n, (0, ""))[0] for n in names):
            label = " or ".join(names)
            missing.append(label)
            why[label] = "; ".join(state[n][1] for n in names if n in state) or "never asked"
    asked = {n for r in need for n in ((r,) if isinstance(r, str) else r)}
    hits = {a.source: a.records for a in answers if a.status == "ok" and any(r.kind != "page" for r in a.records)}
    cut: dict[str, tuple[int, int]] = {}
    for a in answers:
        if a.status == "ok" and a.total and a.total > len(a.records):
            n, t = cut.get(a.source, (0, 0))
            cut[a.source] = (n + len(a.records), t + a.total)
    return Coverage(kinds, "unchecked" if missing else "ok" if hits else "not-found", tuple(missing), why,
                    {s: n for s, (n, _) in state.items() if n},
                    tuple(s for s, recs in hits.items() if s not in asked and all(r.trust == "self-published" for r in recs)),
                    {s: w for s, (n, w) in state.items() if not n and s not in asked}, cut)


def _source_state(source: str, queries: dict[str, list[Answer]], value: bool) -> tuple[int, str]:
    """(queries answered, why not). A source has answered only if every query put to it was answered in the end: one success
    beside a failure used to count as a check. An answer that is stale, or empty for want of a reasonable query, is none."""
    n, by_value = 0, False
    for q, tried in queries.items():
        good = [a for a in tried if a.status in ("ok", "empty") and not a.stale]
        if value and source == "oeis" and good and all(NO_LINKED in a.notes for a in good):
            return 0, NO_LINKED + " (say `linked=()` if there are none)"
        if not good:
            return 0, f"{tried[-1].status}{', only a stale copy' if tried[-1].stale else ''}: {tried[-1].error}"
        if any(a.status == "ok" or a.joined <= AND_LIMIT for a in good):
            n += 1
            by_value |= bool(re.match(r"-?\d+(?: \[|$)", q))
    if not n:
        return 0, f"only asked for more than {AND_LIMIT} words at once, which finds nothing whatever is there"
    if source == "oeis" and value and not by_value:
        return 0, "never asked by value"
    return n, ""


# ---------------------------------------------------------------- the harness's one call

def kinds_for(problem: dict, record: bool = False) -> tuple[str, ...]:
    """The kinds of claim a result on this problem makes, from what its file says. `record`: the result is a computation's."""
    fields = (problem.get("literature") or {}).get("openalex_fields") or []
    first = {"science": "science", "logic": "logic"}.get(problem.get("field"), "theorem")
    physics = 31 in fields or "physics" in " ".join(str(t) for t in problem.get("tags") or []).lower()
    return (first,) + ("physics",) * physics + ("record",) * bool(record)


def own_page(problem: dict) -> Answer:
    """The problem's own page: read now for a catalogue problem, and otherwise the statement and notes in its file."""
    m = re.fullmatch(r"https?://(?:www\.)?erdosproblems\.com/(\d+)/?", str(problem.get("url") or ""))
    if m:
        return ask("erdos-page", m.group(1))
    return manual("problem-page", str(problem.get("id")), "ok", text=f"{problem.get('statement')}\n{problem.get('notes') or ''}")


def look(queries, problem: dict, *, record: bool = False, since: date | None = None) -> tuple[list[dict], dict]:
    """Every query to every source this problem needs: (works, report). Never for a benchmark or masked run, which has a cutoff.
    `report["complete"]` says whether "nothing found" would mean anything; `line`, `errors` and `sources` hold counts and causes
    only, so they may be logged and shown to a model."""
    kinds = kinds_for(problem, record)
    fields = (problem.get("literature") or {}).get("openalex_fields") or [26]
    got = sweep(queries, word_sources(kinds), since=since, math_only=fields == [26])
    c = coverage([*got, own_page(problem)], kinds)
    return works(got), {"complete": c.complete, "line": c.line(), "sources": tally(got), "cut": dict(c.cut),
                        "errors": sorted({f"{a.source}: {a.error}" for a in got if a.error})}


# ---------------------------------------------------------------- how fast a front moves

FRONT_SOURCES = ("zenodo", "github-repos", "github-issues", "arxiv", "rstation", "proofatlas")
FAST = 5                               # records on the topic first public (or changed) inside the window that make a front fast
TABLE_RE = re.compile(r"(?i)\b(?:tables?|records?|best[- ]known|bounds|leaderboard|catalog(?:ue)?s?)\b")
UNFOUND_RE = re.compile(r"(?i)\b(?:(?:was|were|is|are)?\s*not\s+(?:yet\s+)?found|no\s+(?:witness|example|certificate)s?\s+(?:was|were|is|"
                        r"are|found|known)|remain(?:s|ed)?\s+(?:open|uncertified|unresolved|undecided|unknown)|search_incomplete|"
                        r"uncertified|not\s+(?:yet\s+)?(?:certified|decided|settled|resolved|reached)|without\s+(?:an?\s+)?"
                        r"(?:example|witness)|open\s+cells?|still\s+open)\b")


def unfound(text: str, room: int = 400) -> list[str]:
    """The sentences of a README that name cells its authors tried and did not settle: "gaps 636/642 at k=46 were **not**
    found by our searches", "Fourteen even lengths ... remain uncertified". Only sentences with a number in them."""
    text = re.sub(r"\*\*?|`|<[^>]{0,80}>", "", text)
    out = []
    for part in re.split(r"(?<=[.;!?])\s+(?=[A-Z(*$])|\n\s*\n|\n\s*[-*+]\s|\n#+\s", text):
        part = " ".join(part.split())
        if UNFOUND_RE.search(part) and re.search(r"\d", part) and part not in out:
            out.append(part[:room])
    return out


def harvest(repo: str) -> tuple[Answer, list[str]]:
    """The cells a repository says were tried and not found (`unfound`), from its README. An answer that is not `ok` gives
    no sentences, and that says nothing about the repository."""
    a = ask("github-readme", Query(repo))
    return a, (unfound(a.records[0].text) if a.status == "ok" and a.records else [])


@dataclass(frozen=True)
class Front:
    """How busy a topic is right now. Two record agents on 2026-12-27 aimed at entries that a live table elsewhere had beaten
    weeks before: covering arrays against covering-arrays.org while a GitHub table moved daily, and Collatz cycle lengths while
    a 29.9T claim was one day old. `fast` says: re-check the target on the day, against `live_tables` and `newest`.
    `quiet` is only as good as the sources that answered; `unchecked` names those that did not."""
    since: date
    verdict: str                         # fast | quiet | unchecked
    counts: dict                         # source -> distinct records inside the window
    newest: tuple                        # (day, source, ref, title, url), newest first
    live_tables: tuple                   # (ref, title, url, last change): repositories pushed inside the window that call themselves a table
    missing: tuple                       # sources that did not answer every query
    unfound: tuple = ()                  # (repository, sentence): cells a live table's README says were tried and not found

    def line(self) -> str:
        n = sum(self.counts.values())
        return (f"{self.verdict}: {n} record(s) since {self.since} ("
                + ", ".join(f"{s} {k}" for s, k in self.counts.items() if k) + ")"
                + (f"; live tables: {', '.join(t[0] for t in self.live_tables)}" if self.live_tables else "")
                + (f"; NOT answered: {', '.join(self.missing)}" if self.missing else "")
                + (f"; {len(self.unfound)} not-found note(s) in live tables" if self.unfound else ""))


def about(rec: Record, topics) -> bool:
    """The record names every word of at least one wording, each word or a longer form of it ("array" in "arrays"). Zenodo
    and GitHub issues match loosely: on 2026-12-27 half of a front's dated items were off the topic ("spectral form factors"
    for "primorial gaps")."""
    fold = lambda x: unicodedata.normalize("NFKD", x).encode("ascii", "ignore").decode().lower()      # Erdős, Erdos
    have = set(re.findall(r"[a-z0-9]+", fold(f"{rec.id} {rec.title} {rec.text[:600]}")))   # a batch's long file list is not its topic
    stem = lambda w: w[:-1] if len(w) > 3 and w.endswith("s") else w
    wordings = [re.findall(r"[a-z0-9]+", fold(" ".join(words(t)))) for t in topics]
    return any(all(any(h.startswith(stem(w)) for h in have) for w in ws) for ws in wordings if ws)


def front(topics, *, days: int = 30, sources=FRONT_SOURCES, harvest_tables: int = 0) -> Front:
    """What appeared on these topics in the last `days` days, in the places machine-made results appear first. Ask with the
    topic's own words ("covering array", "Collatz cycle"), several wordings. Never for a benchmark or masked run.
    `harvest_tables` > 0 also reads the READMEs of that many live tables, newest first, for cells tried and not found."""
    topics, since = [t for t in topics if words(t)], _now().date() - timedelta(days=days)
    dated = [s for s in sources if SOURCES[s].dates != "none"]
    got = sweep(topics, dated, since=since) if dated else []
    got += [ask(s, Query(t, limit=25)) for s in sources if s not in dated for t in topics]
    pushed = [ask("github-repos", Query(f"{' '.join(words(t))} pushed:>={since}", limit=25))
              for t in topics] if "github-repos" in sources else []
    missing = sorted({a.source for a in [*got, *pushed] if a.status not in ("ok", "empty") or a.stale})
    seen: dict[tuple, tuple] = {}
    for a in got:
        for r in a.records if a.status == "ok" else ():
            day = r.first_public or r.text_date
            if day and day >= since and about(r, topics):
                seen.setdefault((r.source, r.id), (day.isoformat(), r.source, r.ref, r.title, r.url))
    tables = {}
    for a in pushed:
        for r in a.records if a.status == "ok" else ():
            if r.text_date and r.text_date >= since and TABLE_RE.search(f"{r.id} {r.title} {r.text}") and about(r, topics):
                tables.setdefault(r.id, (r.id, r.title, r.url, r.text_date.isoformat()))
    counts = {s: sum(1 for k in seen if k[0] == s) for s in sources}
    verdict = "unchecked" if missing else "fast" if sum(counts.values()) >= FAST or tables else "quiet"
    notes = []
    for t in sorted(tables.values(), key=lambda t: t[3], reverse=True)[:max(0, harvest_tables)]:
        notes += [(t[0], line) for line in harvest(t[0])[1]]
    return Front(since, verdict, counts, tuple(sorted(seen.values(), reverse=True)[:12]), tuple(tables.values()), tuple(missing),
                 tuple(notes))


# ---------------------------------------------------------------- command line

def _show(a: Answer, room: int) -> None:
    print(a.line())
    for n in a.notes:
        print(f"  note: {n}")
    for r in a.records if a.status in ("ok", "empty") else ():
        print(f"- {r.dated or '(no date)'}  {r.ref}  {r.title}  [{r.kind}, {r.trust}]  {r.url}")
        if room and r.text:
            print("    " + " ".join(r.text.split())[:room])


def main(argv=None) -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("ask", help="ask one source one question")
    p.add_argument("source", choices=sorted(SOURCES))
    p.add_argument("query")
    p.add_argument("--since", type=date.fromisoformat)
    p.add_argument("--cutoff", type=date.fromisoformat)
    p.add_argument("--limit", type=int, default=10)
    p.add_argument("--linked", nargs="*", help="OEIS sequences whose b-files are read for the value")
    p.add_argument("--max-age-days", type=float, default=7.0, help="0 asks again whatever is cached")
    p.add_argument("--text", type=int, default=0, metavar="N", help="also print N characters of each record's text")
    p = sub.add_parser("smoke", help="one polite query per source, never from the cache")
    p.add_argument("--only", nargs="*", choices=sorted(SOURCES), default=[])
    p = sub.add_parser("front", help="what appeared on these topics lately, and which tables are live")
    p.add_argument("topics", nargs="+", help="the topic's own words, one wording per argument")
    p.add_argument("--days", type=int, default=30)
    p.add_argument("--harvest", type=int, default=0, metavar="N", help="read N live tables' READMEs for cells not found")
    p = sub.add_parser("harvest", help="the cells one repository's README says were tried and not found")
    p.add_argument("repo", help="owner/name")
    args = ap.parse_args(argv)
    if args.cmd == "harvest":
        a, lines = harvest(args.repo)
        print(a.line())
        for line in lines:
            print(f"- {line}")
        return 0 if lines else 1 if a.status in ("ok", "empty") else 3
    if args.cmd == "front":
        f = front(args.topics, days=args.days, harvest_tables=args.harvest)
        print(f.line())
        for t in f.live_tables:
            print(f"live table: {t[0]}  last change {t[3]}  {t[2]}  {t[1]}")
        for repo, line in f.unfound:
            print(f"not found in {repo}: {line}")
        for d, s, ref, title, url in f.newest:
            print(f"- {d}  {s}  {ref}  {title}  {url}")
        return {"fast": 0, "quiet": 1, "unchecked": 3}[f.verdict]
    if args.cmd == "ask":
        a = ask(args.source, Query(args.query, since=args.since, limit=args.limit, linked=args.linked), cutoff=args.cutoff,
                max_age=timedelta(days=args.max_age_days))
        _show(a, args.text)
        return {"ok": 0, "empty": 1, "failed": 3, "refused": 4}[a.status]
    bad = 0
    for name in args.only or SOURCES:
        s, t = SOURCES[name], time.time()
        a = ask(name, s.control or ("769" if name.startswith("erdos") else "monochromatic sumset"), max_age=timedelta(0))
        good = a.status == "ok" and not a.stale and _found(s.control_hit, a)
        bad += not good
        print(f"{'works ' if good else 'BROKEN'} {time.time() - t:5.1f} s  {a.line()}", flush=True)
    return 3 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
