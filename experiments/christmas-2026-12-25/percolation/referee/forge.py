import json, shutil, subprocess, sys
from pathlib import Path
S = Path(sys.argv[1]); chk = sys.argv[2]
def go(name, src, change, *opt, rng=("0", "1")):
    d = S/"forge"/name; d.mkdir(parents=True, exist_ok=True); C = json.loads((S/"percA_cert"/src/"cert.json").read_text()); change(C); (d/"cert.json").write_text(json.dumps(C))
    for f in (S/"percA_cert"/src).glob("f.*.bin"):
        if not (d/f.name).exists(): (d/f.name).hardlink_to(f)
    r = subprocess.run([sys.executable, "-I", *opt, chk, str(d), *rng], capture_output=True, text=True)
    print(f"{name:22}", "exit", r.returncode, (r.stdout.strip().splitlines() or r.stderr.strip().splitlines() or ["-"])[-1][:110] if r.returncode == 0 else r.stderr.strip().splitlines()[-1][:110])
def m(C): [r.update(m=-1) for s in C["segments"] for r in s["patches"]]
def m0(C): [r.update(m=0) for s in C["segments"] for r in s["patches"]]
go("negative-unit", "SS_7_lower", lambda C: C.update(U=-10000000)); go("m-minus-one", "SS_7_lower", m); go("m-zero", "SS_7_lower", m0)
go("negative-D", "SS_7_lower", lambda C: C.update(D=-int(C["D"]), path=[[-int(x) for x in r] for r in C["path"]]))
go("optimised-python", "SS_7_lower", lambda C: None, "-O"); go("untouched", "SS_7_lower", lambda C: None)
