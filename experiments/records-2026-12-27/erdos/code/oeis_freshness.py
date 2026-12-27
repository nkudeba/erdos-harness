"""For every OEIS sequence the records survey attaches to an open problem, compare the survey's snapshot
(2026-10-15) with the live entry: terms in the entry, revision number, last change, keywords.
Writes ../oeis_freshness.json. One request per second, honest UA."""
import json, sys, time, urllib.request
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
UA = "erdos-harness research (non-commercial)"
sv = json.load(open(ROOT / "atlas-data/records/survey.json"))
seqs = {}
for r in sv["records"]:
    if r["state"] not in ("open", "falsifiable", "verifiable", "decidable"):
        continue
    for o in r.get("oeis", []):
        if o.get("more"):
            seqs.setdefault(o["id"], {"survey": o, "problems": []})["problems"].append(r["problem"])
out = {}
for i, (aid, rec) in enumerate(sorted(seqs.items())):
    url = f"https://oeis.org/search?q=id:{aid}&fmt=json"
    try:
        d = json.loads(urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": UA}), timeout=30).read())
        res = d[0] if isinstance(d, list) else (d.get("results") or [None])[0]
    except Exception as e:
        res = None; print(aid, "failed", e, file=sys.stderr)
    if res:
        terms = len(res.get("data", "").split(","))
        out[aid] = {"problems": rec["problems"], "survey_terms": rec["survey"]["terms_in_entry"],
                    "survey_known": rec["survey"]["known_terms"], "survey_revision": rec["survey"].get("revision"),
                    "survey_revised": rec["survey"].get("revised"), "live_terms": terms,
                    "live_revision": res.get("revision"), "live_time": res.get("time"),
                    "keywords": res.get("keyword"), "name": res.get("name", "")[:120]}
    time.sleep(1.0)
(HERE.parent / "oeis_freshness.json").write_text(json.dumps(out, indent=1))
ch = [a for a, v in out.items() if v["live_revision"] != v["survey_revision"]]
grew = [a for a, v in out.items() if v["live_terms"] > v["survey_terms"]]
print(f"{len(out)} sequences read of {len(seqs)}; revised since survey: {len(ch)}; more terms in entry: {len(grew)}")
for a in sorted(out, key=lambda a: out[a]["live_time"] or ""):
    v = out[a]
    print(a, v["problems"], f"terms {v['survey_terms']}->{v['live_terms']}", f"rev {v['survey_revision']}->{v['live_revision']}",
          (v["live_time"] or "")[:10], v["keywords"], v["name"][:70])
