"""Fetch erdosproblems.com main page, forum thread and proof-claims page as text into ../forum/.
Reuses the text extraction of atlas-data/fetch_forum.py; writes only inside this experiment folder."""
import sys, time, urllib.request, http.client, json
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "atlas-data"))
from fetch_forum import text_of
UA = "erdos-harness research (non-commercial)"
OUT = HERE.parent / "forum"

def fetch(url):
    try:
        req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "text/html"})
        with urllib.request.urlopen(req, timeout=40) as r:
            return r.read().decode("utf-8", errors="replace"), r.status
    except urllib.error.HTTPError as e:
        return None, e.code
    except (http.client.HTTPException, OSError) as e:
        return None, str(e)

for pid in sys.argv[1:]:
    for part, url in (("page", f"https://www.erdosproblems.com/{pid}"),
                      ("thread", f"https://www.erdosproblems.com/forum/thread/{pid}"),
                      ("claims", f"https://www.erdosproblems.com/forum/thread/{pid}/proof-claims")):
        page, st = fetch(url)
        txt = text_of(page) if page else f"NOT READ: {st}"
        (OUT / f"{pid}.{part}.txt").write_text(txt, encoding="utf-8")
        print(pid, part, st if page is None else len(txt))
        if st in (403, 429):
            print("refused; stopping"); sys.exit(1)
        time.sleep(1.5)
