# pg.py <pack dir relative to the scratchpad>: gate a pack with the frozen compass and print what each known method settles, by size
import json, sys, time
from pathlib import Path
sys.path.insert(0, str(Path.home() / "cpfrozen3"))
import compass as C
P = Path("/mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad")
t0 = time.time()
c = C.gate(*C.read_dir(P / sys.argv[1]))
out = {"ok": c["ok"], "problems": c["problems"], "notes": c["notes"], "gate_seconds": round(time.time() - t0, 1)}
for p in ("train", "held"):
    if p in c and all(p in m.get("marks", {}) for m in c["known"]):
        out[p] = {m["name"]: {z: round(sum(v) / len(v), 3) for z, v in C.by_size(c, p, m["marks"][p]).items()} for m in c["known"]}
        out[p + " left by all known methods (mean of 1 - best mark)"] = C.leftover(c, p)
print(json.dumps(out, indent=1))
