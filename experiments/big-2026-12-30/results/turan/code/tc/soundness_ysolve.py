"""Soundness test of tc/ysolve.py (component regions with known outside values) at k = 6, S = 6, where
tc/fenum.py found 140 extra genuine solutions (tc/other_n6_S6_*.npy).  For every genuine f and every
scenario of tc/scen.py that f realises, the candidates that f itself satisfies (positive witnesses for
probe value 1, negative for probe value 0) must NOT be reported 'refuted' by ysolve."""
import sys, os, glob, pickle, subprocess
sys.path.insert(0, '.'); sys.path.insert(0, 'tc')
import numpy as np
from canon import decode
from scen import a_core_d
k, S = 6, 6
d = np.load(f'data_n{k}.npz'); codes = [int(c) for c in d['codes']]
degs = [[a.bit_count() for a in decode(k, c)] for c in codes]
niso = [x.count(0) for x in degs]
need = {}          # key string -> set of candidate codes that must not be refuted
for fn in sorted(glob.glob(f'tc/other_n{k}_S{S}_*.npy')):
    f = list(np.load(fn)); C = len(codes)
    pos = [g for g in range(C) if f[g] == 1]
    T = max(niso[g] for g in pos)
    if T >= 1:
        m = min(codes[g].bit_count() for g in pos if niso[g] == T)
        need.setdefault(f'a{T}-{m}', set()).update(codes[g] for g in pos if niso[g] == T and codes[g].bit_count() == m)
        continue
    dom = [g for g in range(C) if max(degs[g]) == k - 1]
    bvals = {f[g] for g in dom}
    if len(bvals) != 1: continue
    b = bvals.pop()
    M = [g for g in range(C) if min(degs[g]) >= 1 and max(degs[g]) <= k - 2]
    PM = min(M, key=lambda g: codes[g].bit_count())
    if f[PM] == 0:
        Mpos = [g for g in M if f[g] == 1]
        if not Mpos: continue
        m1 = min(codes[g].bit_count() for g in Mpos)
        need.setdefault(f'c{b}neg{m1}', set()).update(codes[g] for g in Mpos if codes[g].bit_count() == m1)
    else:
        Mneg = [g for g in M if f[g] == 0]
        if not Mneg: continue
        m0 = min(codes[g].bit_count() for g in Mneg)
        need.setdefault(f'c{b}pos{m0}', set()).update(codes[g] for g in Mneg if codes[g].bit_count() == m0)
print('scenarios realised by genuine solutions:', {kk: len(v) for kk, v in sorted(need.items())})
for fn in glob.glob(f'tc/ystate_n{k}_S{S}.pkl'): os.remove(fn)
subprocess.run([sys.executable, 'tc/ysolve.py', str(k), str(S), ','.join(sorted(need)), '300'], capture_output=True)
st = pickle.load(open(f'tc/ystate_n{k}_S{S}.pkl', 'rb'))
from ysolve import parse_key
bad = 0; checked = 0
for kk, cs in sorted(need.items()):
    ent = st[parse_key(kk)]
    for c in cs:
        # only candidates that pass the scenario filter are probed by ysolve
        checked += 1
        if c in ent['refuted']:
            bad += 1; print('  UNSOUND?', kk, c)
print(f'checked {checked} genuine witnesses; wrongly refuted {bad}; test', 'PASSED' if bad == 0 else 'FAILED')
from collections import Counter
stat = Counter()
for kk, cs in sorted(need.items()):
    ent = st[parse_key(kk)]
    for c in cs:
        stat[ent['open'].get(c, 'refuted' if c in ent['refuted'] else 'not a candidate')] += 1
print('ysolve status of the genuine witnesses:', dict(stat))
