"""Read the public covering-arrays.org table pages (successor of Colbourn's tables) and keep only the best-known rows."""
import json, re, subprocess, sys, time
UA = "erdos-harness research (non-commercial)"
out = {}
for t in (2, 3, 4):
    for v in range(2, 9):
        url = f"https://covering-arrays.org/ca/uniform/{t}/{v}"
        html = subprocess.run(["curl", "-s", "-m", "40", "-A", UA, url], capture_output=True, text=True).stdout
        m = re.search(r'__RESOLVED_RESOURCES\[2\] = "(.*?)";\s*(?:__|</script>)', html, re.S)
        if not m:
            print("no data", t, v, len(html)); continue
        data = json.loads(json.loads('"' + m.group(1) + '"'))
        rows = data["Ok"]["rows"]
        out[f"{t}/{v}"] = [{"k": r["k"], "n": r["n"], "avail": r["availability"],
                            "src": "; ".join((s.get("source") or s.get("method_name") or "?") for s in r["supports"])} for r in rows]
        print(t, v, len(rows), flush=True)
        time.sleep(1.5)
json.dump(out, open(sys.argv[1], "w"), indent=0)
