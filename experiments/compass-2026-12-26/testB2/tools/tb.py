# tb.py init <q> | brief <q> <g|u> <lens...> | file <q> <g|u|both> <round> <answer file> | final <q>
import json, shutil, sys
from pathlib import Path
sys.path.insert(0, str(Path.home() / "cpfrozen3"))
import compass as C
import evolve
P = Path("/mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad")
R = Path.home() / "cptb"
cmd, q = sys.argv[1], sys.argv[2]
d = lambda arm: R / f"{q}-{arm}"
if cmd == "init":
    c = C.gate(*C.read_dir(P / ("hard/" + q[2:] if q.startswith("h-") else "packs/" + q)))
    assert c["ok"], c["problems"]
    for arm in ("base", "g", "u"):
        for x in (d(arm), evolve._beside(d(arm))):
            shutil.rmtree(x, ignore_errors=True)
        C.save(d(arm), c)
    print("ok", q, C.leftover(c, "train"))
elif cmd == "brief":
    c = C.load(d("g" if sys.argv[3] == "g" else "base"))
    lens = [C.LENSES[int(i) % len(C.LENSES)] for i in sys.argv[4:]]
    p = C.prompt(c, ("x", "@@L@@"), C.pick_parents(c) if sys.argv[3] == "g" else [])
    many = "\n".join(f"  {k}. {a}: {b}" for k, (a, b) in enumerate(lens, 1))
    p = p.replace("YOUR LENS (x): @@L@@", f"WRITE {len(lens)} IDEAS, one for each lens below, as different from each other as you can:\n{many}")
    p = p.replace("You propose one new idea for a hard problem.", "You propose new ideas for a hard problem.")
    print(p.replace("Answer in exactly this form:", f"Answer with {len(lens)} blocks, one per lens and in order, each in exactly this form:"))
elif cmd == "file":
    arms = ["g", "u"] if sys.argv[3] == "both" else [sys.argv[3]]
    ideas = C.parse_ideas((P / sys.argv[5]).read_text(encoding="utf-8"))
    for arm in arms:
        c = C.load(d(arm))
        for x in ideas[:4]:
            r = C.submit(c, x["code"], x["mechanism"], round=int(sys.argv[4]), theorem=x["theorem"])
            print(arm, C.line({**r, "mechanism": ""}).replace("\n", " ")[:220])
        C.save(d(arm), c)
    print("parsed", len(ideas))
elif cmd == "share":                     # the unguided arm takes the guided arm's round-1 measurements, so both start identical
    C.save(d("u"), C.load(d("g")))
    print("shared", len(C.load(d("u"))["ideas"]))
elif cmd == "final":
    res = {"q": q}
    for arm in ("g", "u"):
        c = C.load(d(arm))
        live = [i for i in c["ideas"] if i.get("marks")]
        best = max(live, key=lambda i: (sum(i["marks"]["train"]), -int(i["id"][1:])), default=None)
        base = C.pool({**c, "ideas": []}, "held")
        def held_gain(i):
            g = [max(0.0, a - b) for a, b in zip(i["marks"]["held"], base)]; l = [1 - b for b in base]
            return sum(g) / sum(l) if sum(l) else 0.0
        res[arm] = {"n": len(c["ideas"]), "measured": len(live), "best": best and best["id"], "best_round": best and best.get("round"),
                    "best_train_cov": best and round(sum(best["marks"]["train"]) / len(best["marks"]["train"]), 3),
                    "best_held_gain": best and round(held_gain(best), 3),
                    "complete": sum(1 for i in live if min(i["marks"]["train"] + i["marks"]["held"]) >= 1 - 1e-6),
                    "pool_held_left": round(sum(C.leftover(c, "held").values()) / len(C.leftover(c, "held")), 3),
                    "pool_train_left": round(sum(C.leftover(c, "train").values()) / len(C.leftover(c, "train")), 3),
                    "max_held_gain_any": round(max((held_gain(i) for i in live), default=0.0), 3),
                    "by_round": {r: round(max((held_gain(i) for i in live if i.get("round") == r), default=0.0), 3) for r in (1, 2, 3)}}
    print(json.dumps(res))
