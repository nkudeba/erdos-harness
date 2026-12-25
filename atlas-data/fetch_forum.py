"""Cache the forum thread and proof-claims page for chosen problems.

The main problem page is not the whole record. #488's claimed counterexample lives only on its proof-claims
page, and #287's "no counterexample below 4e19" certificates live only in its forum thread. The ranker reads
whatever this has cached, so a claimed resolution or a published exhaustive check stops being invisible.

    python3 atlas-data/fetch_forum.py --problems 488 287 848
    python3 atlas-data/fetch_forum.py --finite-certificate      # every open falsifiable/verifiable/decidable

Cached under atlas-data/forum/<n>.json. Re-fetch with --refresh. Polite by default: one request at a time
with a pause, and an honest generic User-Agent, which the site accepts (checked 2026-12-25; it used to pose as Chrome).

A refresh that fails never erases what is known. Until 2026-12-25 it wrote empty text over the record, so #769's two
proof claims became none whenever the site was down, and the campaign would have spent on a claimed problem. A page that
could not be read now keeps its old text and the date that text was read, and the exit code is 1.
"""
import argparse, contextlib, html, http.client, json, os, re, sys, tempfile, time, urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CACHE = ROOT / "atlas-data" / "forum"
PARTS = ("thread", "claims")
CLAIMS_PAGE = re.compile(r"There (?:are|is) \d+ proof claims?|No proof claims have been submitted")
UA = "Mozilla/5.0 (compatible; literature-lookup/1.0)"      # the one evidence.py sends


def text_of(page: str) -> str:
    h = re.sub(r"(?s)<(script|style)[^>]*>.*?</\1>", "", page)
    h = re.sub(r"<br\s*/?>|</(p|div|li|h\d|tr|article)>", "\n", h)
    t = html.unescape(re.sub(r"<[^>]+>", "", h))
    return re.sub(r"\n\s*\n+", "\n", re.sub(r"[ \t]+", " ", t)).strip()


def fetch(url: str, timeout: int = 30) -> str | None:
    try:
        req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "text/html"})
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.read().decode("utf-8", errors="replace")
    except (http.client.HTTPException, OSError):     # URLError, HTTPError and timeouts are OSErrors
        return None   # not read: the caller keeps what it had


def capture(pid: int, pause: float = 1.0) -> dict:
    """Both pages as text. A page counts as read only if it is this problem's: a login or maintenance page is not, and a
    claims page always says how many claims there are, or that there are none."""
    texts = {}
    for part, path in (("thread", ""), ("claims", "/proof-claims")):
        page = fetch(f"https://www.erdosproblems.com/forum/thread/{pid}{path}")
        time.sleep(pause)
        text = text_of(page) if page else ""
        shown = re.search(rf"#{pid}(?!\d)", text) and (part == "thread" or CLAIMS_PAGE.search(text))
        texts[part] = text if shown else None
    return {"problem": pid, "fetched": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "thread": (texts["thread"] or "")[:200000], "claims": (texts["claims"] or "")[:60000],
            "thread_available": texts["thread"] is not None, "claims_available": texts["claims"] is not None}


def keep_known(new: dict, old: dict | None) -> dict | None:
    """What to store after a fetch: `new`, with each page that was not read taken from `old`. `fetched` is then the older
    date, so no reader takes old text for today's, and `<page>_fetched` gives each page's own. None when neither page was
    read: leave the file alone."""
    if not any(new[f"{p}_available"] for p in PARTS):
        return None
    out, dates = dict(new), {}
    for p in PARTS:
        if new[f"{p}_available"]:
            dates[p] = new["fetched"]
        elif (old or {}).get(p):
            out.update({p: old[p], f"{p}_available": True})
            dates[p] = old.get(f"{p}_fetched") or old.get("fetched") or ""
    if len(set(dates.values())) > 1:
        out.update({"fetched": min(dates.values()), **{f"{p}_fetched": d for p, d in dates.items()}})
    return out


def write_record(path: Path, record: dict) -> None:
    """Write beside the file and rename, so an interrupted write cannot leave half a record."""
    fd, tmp = tempfile.mkstemp(dir=str(path.parent), prefix=f".{path.name}.", suffix=".tmp")
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
            f.write(json.dumps(record, ensure_ascii=False, indent=1) + "\n")
        os.replace(tmp, path)
    except BaseException:
        with contextlib.suppress(OSError):
            os.unlink(tmp)
        raise


def load_cached(pid: int) -> dict | None:
    f = CACHE / f"{pid}.json"
    try:
        d = json.loads(f.read_text(encoding="utf-8"))
        return d if isinstance(d, dict) else None
    except (OSError, ValueError):
        return None


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--problems", nargs="*", type=int, default=[])
    ap.add_argument("--finite-certificate", action="store_true",
                    help="every unsolved problem the catalogue calls falsifiable/verifiable/decidable")
    ap.add_argument("--reviewed", action="store_true", help="every problem in reviewed.json")
    ap.add_argument("--refresh", action="store_true", help="re-fetch even when cached")
    ap.add_argument("--pause", type=float, default=1.0)
    args = ap.parse_args()

    ids = set(args.problems)
    if args.finite_certificate or args.reviewed:
        try:
            ranked = json.loads((ROOT / "atlas-data" / "rankings.json").read_text(encoding="utf-8"))["problems"]
        except (OSError, ValueError, KeyError):
            print("rankings.json is required for --finite-certificate/--reviewed", file=sys.stderr)
            return 2
        if args.finite_certificate:
            ids |= {r["id"] for r in ranked
                    if r["status"] == "Unsolved" and r["state"] in ("falsifiable", "verifiable", "decidable")}
        if args.reviewed:
            ids |= {int(k) for k in json.loads((ROOT / "atlas-data" / "reviewed.json").read_text(encoding="utf-8"))}
    if not ids:
        print("nothing to fetch: pass --problems, --finite-certificate or --reviewed", file=sys.stderr)
        return 2

    CACHE.mkdir(parents=True, exist_ok=True)
    fetched = skipped = failed = 0
    for pid in sorted(ids):
        old = load_cached(pid)
        if not args.refresh and old and all(old.get(f"{p}_available") for p in PARTS):
            skipped += 1
            continue
        new = capture(pid, args.pause)
        unread = [p for p in PARTS if not new[f"{p}_available"]]
        record = keep_known(new, old)
        if record is not None:
            write_record(CACHE / f"{pid}.json", record)
            fetched += 1
            flags = "".join(["t" if record["thread"] else "-", "c" if record["claims"] else "-"])
            print(f"  #{pid} [{flags}] thread {len(record['thread'])}b claims {len(record['claims'])}b", flush=True)
        if unread:
            failed += 1
            kept = [p for p in unread if (old or {}).get(p)]
            print(f"  #{pid} NOT READ: {' and '.join(unread)}; " + (f"kept the {' and '.join(kept)} of {(old or {}).get('fetched')}"
                  if kept else "nothing is known of it"), file=sys.stderr, flush=True)
    print(f"fetched {fetched}, already cached {skipped}, not fully read {failed}; run `python3 atlas-data/rank_problems.py` to use them")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
