"""Read Test B2's saved marks again with the rules of 27 December 2026. Runs in WSL, where the test's state lives:
python3 reread_new_rules.py <folder with compass.py> [<state folder, default ~/cptb>]. Nothing is run or saved."""
import sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
import compass as C
state = Path(sys.argv[2]) if len(sys.argv) > 2 else Path.home() / "cptb"
warm = ("warmer", "settles all")
tally = {}
for q in "ap3free hadamard golfers graceful zarank covarray mols".split():
    for arm in "gu":
        c = C.load(state / f"h-{q}-{arm}")
        base = C.pool({**c, "ideas": []}, "held")
        room = sum(1 - b for b in base)
        gain = lambda i: sum(max(0.0, a - b) for a, b in zip(i["marks"]["held"], base)) / room
        live = [i for i in c["ideas"] if i.get("marks")]
        first = gain(max((i for i in live if i["round"] == 1), key=lambda i: sum(i["marks"]["train"])))
        old = {i["id"]: i["train"]["word"] for i in live}
        passed = [i["id"] for i in C.ranked(c)]
        for part in ("train", "held"):
            C.reread(c, part)
        for i in live:
            t, h = i["train"], i["held"]
            if t["word"] != old[i["id"]]:
                print(q, arm, i["id"], old[i["id"]], "->", t["word"], f"{t['new']} of {t['of']}; held {h['word']} {h['new']} of {h['of']}")
            if i["round"] > 1:
                for rule, word in (("old", old[i["id"]]), ("new", t["word"])):
                    k = (rule, "warmer" if word in warm else "other")
                    n, good = tally.get(k, (0, 0))
                    tally[k] = (n + 1, good + (gain(i) >= first + 0.02))
        now = [i["id"] for i in C.ranked(c)]
        if now != passed:
            print(q, arm, "passed on to sessions:", passed, "->", now)
for k, (n, good) in sorted(tally.items()):
    print(*k, f"{good} of {n} beat round 1 on held-out sizes by 0.02")
c = C.load(state / "h-mols-g")
for i in c["ideas"][4:]:
    i["parents"] = [p["id"] for p in C.pick_parents({**c, "ideas": c["ideas"][:4 if i["round"] == 2 else 8]})]
C.reread(c)
for i in c["ideas"][4:]:
    print("latin squares", C.line({**i, "mechanism": ""}))
