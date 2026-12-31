"""Soundness test of the region solvers on an instance with genuine extra solutions: k = 6, S = 6.
tc/fenum.py 6 6 lists all 144 properties with f(empty) = 0 and s <= 6 (140 OTHER saved as npy).
For each, T = max #isolated vertices of a positive graph, m = fewest edges of a positive graph with T
isolated vertices.  For every (T, m) realised by a genuine solution, the solvers must NOT refute it:
tc/rsolve.py (r = 1, T >= 2), tc/rsolve_r.py (r = 2, T >= 2) must report SOLUTION for (T, m), and
tc/vsolve.py must report NONEMPTY for T (it stops at its first solution)."""
import sys, os, glob, pickle, subprocess
sys.path.insert(0, '.')
import numpy as np
from solve import load
from canon import decode
k, S = 6, 6
m_, comp, nb = load(k)
d = np.load(f'data_n{k}.npz'); codes = [int(c) for c in d['codes']]
niso = [[a.bit_count() for a in decode(k, c)].count(0) for c in codes]
TM = {}
for fn in sorted(glob.glob(f'tc/other_n{k}_S{S}_*.npy')):
    f = list(np.load(fn))
    smax = max(sum(w for h, w in nb[g].items() if f[h] != f[g]) for g in range(len(codes)))
    assert smax <= S, (fn, smax)
    pos = [g for g in range(len(codes)) if f[g] == 1]
    T = max(niso[g] for g in pos)
    m = min(codes[g].bit_count() for g in pos if niso[g] == T)
    TM.setdefault((T, m), 0); TM[(T, m)] += 1
print('realised (T, m):', dict(sorted(TM.items())))
for f in glob.glob(f'tc/rstate_k{k}_S{S}*.pkl'): os.remove(f)
Ts = sorted({T for T, m in TM if T >= 2})
tl = ','.join(map(str, Ts))
subprocess.run([sys.executable, 'tc/rsolve.py', str(k), str(S), '100', tl], capture_output=True)
subprocess.run([sys.executable, 'tc/rsolve_r.py', str(k), str(S), '100', tl, '2'], capture_output=True)
st1 = pickle.load(open(f'tc/rstate_k{k}_S{S}.pkl', 'rb'))
st2 = pickle.load(open(f'tc/rstate_k{k}_S{S}_r2.pkl', 'rb'))
bad = 0
for (T, m) in sorted(TM):
    if T >= 2:
        r1, r2 = st1.get((T, m)), st2.get((T, m))
        ok = (r1 == 'SOLUTION' and r2 == 'SOLUTION')
        bad += not ok
        print(f'  (T={T}, m={m}): rsolve {r1}, rsolve_r(r=2) {r2} {"ok" if ok else "UNSOUND?"}')
if any(T == 1 for T, m in TM):
    out = subprocess.run([sys.executable, 'tc/vsolve.py', str(k), str(S), '1', '100'], capture_output=True, text=True).stdout
    line = [l for l in out.splitlines() if 'RESULT' in l][0]
    ok = 'NONEMPTY' in line; bad += not ok
    print('  T=1:', line, 'ok' if ok else 'UNSOUND?')
print('soundness test:', 'PASSED' if bad == 0 else f'FAILED ({bad})')
