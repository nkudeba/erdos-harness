"""Step 0: run every Test B2 covarray proposer program on held-out-size instances, check each array independently."""
import json, re, subprocess, sys, os, itertools
ANS = "/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/compass-2026-12-26/testB2/answers"
files = [("both-r1", 1), ("g-r2", 5), ("g-r3", 9), ("u-r2", 5), ("u-r3", 9)]
WORK = os.path.expanduser("~/rec-covering-arrays/step0")
os.makedirs(WORK, exist_ok=True)
progs = []
for tag, base in files:
    txt = open(f"{ANS}/h-covarray-{tag}-answer.txt").read()
    blocks = re.findall(r"```python\n(.*?)```", txt, re.S)
    for i, b in enumerate(blocks):
        name = f"{tag}-i{base+i}"
        p = f"{WORK}/{name}.py"
        open(p, "w").write(b)
        progs.append((name, p))
INST = [(80, 3), (150, 3), (60, 4), (110, 4), (45, 5), (90, 5), (40, 6), (70, 6), (35, 7), (60, 7)]
RUN = '''
import json,sys,importlib.util
spec=importlib.util.spec_from_file_location("m",sys.argv[1]);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
x={"k":int(sys.argv[2]),"v":int(sys.argv[3])}
out=m.solve(x)
if hasattr(out,"__next__"):
    last=None
    try:
        for o in out: last=o
    except Exception: pass
    out=last
print(json.dumps(out))
'''
open(f"{WORK}/run1.py", "w").write(RUN)

def ok(arr, k, v):
    if not isinstance(arr, list) or not arr: return False
    if any((not isinstance(r, list)) or len(r) != k or any((not isinstance(a, int)) or a < 0 or a >= v for a in r) for r in arr): return False
    for i, j in itertools.combinations(range(k), 2):
        if len({(r[i], r[j]) for r in arr}) < v * v: return False
    return True

res = {}
for name, p in progs:
    for k, v in INST:
        try:
            r = subprocess.run(["timeout", "10", "nice", "-n", "19", "python3", f"{WORK}/run1.py", p, str(k), str(v)],
                               capture_output=True, text=True, timeout=15)
            arr = json.loads(r.stdout.strip().splitlines()[-1]) if r.stdout.strip() else None
        except Exception as e:
            arr = None
        N = len(arr) if arr and ok(arr, k, v) else None
        res[f"{name} {k} {v}"] = N
        print(name, k, v, N, flush=True)
json.dump(res, open(f"{WORK}/results.json", "w"), indent=0)
