"""Soundness test of tc/bengine.py (per-class bounds) on an instance WITH a genuine solution.
N = 10, bounds 9 (isolated-free), 9 (one isolated vertex), 1 (two isolated vertices), 9 otherwise.
B = [delta >= 1] satisfies these bounds (at H with two isolated vertices only the join of the two is
sensitive) and the facts (isolated -> 0).  So probing 5K2 := 1 must not give a conflict, lookahead must
not refute it, and every value derived must agree with B.
Usage: python tc/soundness_b.py"""
import sys, os, time, pickle
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from bengine import BEngine
from lookahead import refute
from canon import decode
from cache4 import load_cache
from memutil import mem

N = 10; S = 9
def niso(g): return sum(1 for a in decode(N, g) if a == 0)
def main():
    t0 = time.time()
    info = load_cache(N)
    levels = pickle.load(open('tc/levels_n10_L9.pkl', 'rb'))
    sb = lambda g: 1 if niso(g) == 2 else S
    orc = lambda g: 0 if niso(g) > 0 else None
    E = BEngine(N, S, info, orc, sb); E.deadline = t0 + 400
    K = [g for g in levels[5] if niso(g) == 0][0]
    r, size = E.run(K, 1, 10 ** 9, 10 ** 6, True)
    bad = sum(1 for g, v in E.val.items() if v != (1 if niso(g) == 0 else 0))
    print(f'probe 5K2 := 1: {r}, derived {size} values, disagreeing with B: {bad} ({time.time()-t0:.0f}s)', flush=True)
    # probes of all isolated-free 6- and 7-edge classes := 1 and := 0 under 5K2 = 1: B-consistent value never conflicts
    conf = 0; tested = 0
    for m in (6, 7):
        for g in levels[m]:
            if niso(g) == 0 and g not in E.val:
                r1, _ = E.run(g, 1, 10 ** 9, 20000, False); tested += 1
                if r1 == 'conflict': conf += 1
    print(f'B-consistent probes: {tested}, conflicts {conf} (must be 0) ({time.time()-t0:.0f}s)', flush=True)
    ok, _ = refute(E, [(K, 1)], 1, {'top': 20, 'budget': 5000})
    print(f'lookahead refutes 5K2 := 1: {ok} (must be False) ({time.time()-t0:.0f}s) mem {mem()}', flush=True)

if __name__ == '__main__':
    main()
