"""Level-ordered failed-literal probing WITHOUT the equality closure (pure value propagation
on classes), with statistics on how many classes each refuting probe touches.
Induction: process classes in order of edge count; when probing K, all classes refuted so far
are 0.  Usage: python probe_stats.py n [s]"""
import sys, time
from solve import load
from dpll import PB

n = int(sys.argv[1]); s = int(sys.argv[2]) if len(sys.argv) > 2 else n - 2
t0 = time.time()
m, comp, nb = load(n)
C = len(m)
cons = [(g, sorted(nb[g].items())) for g in range(C)]
pb = PB(C, cons, s)
pb.assign(0, 0); assert pb.propagate(0)
lens = []; maxlev = []
order = sorted(range(C), key=lambda g: m[g])
stuck = []
for K in order:
    if pb.val[K] >= 0: continue
    mk = len(pb.trail)
    pb.assign(K, 1)
    ok = pb.propagate(mk)
    touched = pb.trail[mk:]
    lens.append(len(touched)); maxlev.append(max(m[g] for g in touched))
    pb.undo(mk)
    if ok:
        stuck.append(K)
        continue
    pb.assign(K, 0); assert pb.propagate(mk)
print(f'n={n} s={s}: probes={len(lens)}, not refuted by single probe: {len(stuck)}; '
      f'assigned 0 total {sum(1 for v in pb.val if v==0)}/{C}')
import statistics
print(' trail length: max', max(lens), 'mean', round(statistics.mean(lens), 1))
print(' highest level reached: max', max(maxlev))
print(' time', round(time.time() - t0, 1))
