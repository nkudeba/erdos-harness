# every idea in every pack and arm: round, training coverage, newly settled, reading, held-out gain
import sys, json
from pathlib import Path
sys.path.insert(0, str(Path.home() / "cpfrozen3"))
import compass as C
R = Path.home() / "cptb"
out = {}
for q in ["ap3free", "graceful", "zarank", "golfers", "covarray", "hadamard", "mols"]:
    for arm in ("g", "u"):
        c = C.load(R / f"h-{q}-{arm}")
        base = C.pool({**c, "ideas": []}, "held")
        rows = []
        for i in c["ideas"]:
            hg = None
            if i.get("marks") and i["marks"].get("held"):
                g = [max(0.0, a - b) for a, b in zip(i["marks"]["held"], base)]; l = [1 - b for b in base]
                hg = round(sum(g) / max(sum(l), 1e-9), 3)
            t = i.get("train") or {}
            rows.append({"id": i["id"], "round": i.get("round"), "word": t.get("word"), "train_cov": t.get("coverage"),
                         "new": t.get("new"), "held_gain": hg})
        out[f"{q}-{arm}"] = rows
json.dump(out, sys.stdout, indent=0)
