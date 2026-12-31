"""Step (a), case T = 1, at (k, S) = (11, 9), by the T-decomposition (see tc/vsolve.py):
g(H) := f(H + K1) on N = 10 vertices satisfies
   g = 0 on graphs with an isolated vertex;  s(g, H) <= 9 for all H;
   s(g, H) <= floor(9/2) = 4 if H has exactly one isolated vertex;  <= floor(9/3) = 3 if exactly two;
   g not 0 on isolated-free graphs (T = 1).
Scenario m = fewest edges of a positive isolated-free H (5 <= m <= 9: a minimal one has all m deletions
sensitive).  Facts: isolated -> 0, isolated-free with < m edges -> 0.  Every isolated-free m-edge class
is probed := 1 and refuted by propagation (tc/bengine.py = lazy engine with per-class bounds) or by
failed-literal lookahead (lookahead.refute).  Refuted candidates are kept as facts := 0.
Usage: python tc/t1_k11.py maxsec [mlist] [depth top budget]     (state tc/t1_k11_state.pkl, resumable)
With env DOM=1 (state tc/t1_k11_dom_state.pkl): extra facts g = 0 on graphs with a vertex of degree 9.
  Justification (conditional on step (a) at (10,9), tc/vsolve.py + tc/rsolve.py): s(g) <= 9 at every
  10-vertex graph, so g' = g o complement (or 1 - g o complement, normalised to g'(empty) = 0) is a
  10-vertex property with s <= 9; by step (a) at (10,9) it vanishes on graphs with an isolated vertex,
  i.e. g = b := g(K10) on graphs with a dominating vertex.  b = 1 is impossible: at H = K9 + K1 (one
  isolated vertex z) all 9 joins z-v give graphs with a dominating vertex, so s(g, H) = 9 > 4.  So b = 0.
"""
import sys, os, time, pickle
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from bengine import BEngine
from lookahead import refute, tree_size
from canon import decode
from cache4 import load_cache, save_cache
from memutil import mem

N = 10; S = 9

def niso(g):
    return sum(1 for a in decode(N, g) if a == 0)

def main():
    maxsec = float(sys.argv[1])
    mlist = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else list(range(5, 10))
    depth = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    top = int(sys.argv[4]) if len(sys.argv) > 4 else 40
    budget = int(sys.argv[5]) if len(sys.argv) > 5 else 20000
    t0 = time.time(); deadline = t0 + maxsec
    levels = pickle.load(open('tc/levels_n10_L9.pkl', 'rb'))
    info = load_cache(N); n0 = len(info)
    DOM = os.environ.get('DOM', '') == '1'
    TAG = os.environ.get('TAG', '')
    stf = 'tc/t1_k11_dom_state.pkl' if DOM else (f'tc/t1_k11_{TAG}_state.pkl' if TAG else 'tc/t1_k11_state.pkl')
    state = pickle.load(open(stf, 'rb')) if os.path.exists(stf) else {}
    memo_t = {}
    def t_of(g):
        t = memo_t.get(g)
        if t is None:
            t = niso(g)
            if len(memo_t) < 4_000_000: memo_t[g] = t
        return t
    memo_d = {}
    def maxdeg(g):
        d = memo_d.get(g)
        if d is None:
            d = max(a.bit_count() for a in decode(N, g))
            if len(memo_d) < 4_000_000: memo_d[g] = d
        return d
    def sb(g):
        t = t_of(g)
        return 4 if t == 1 else (3 if t == 2 else S)
    print(f'T=1 at (11,9){" with dom->0 facts" if DOM else ""}: N=10, bounds 9/4/3; infos {n0} ({time.time()-t0:.0f}s) mem {mem()}', flush=True)
    allok = True
    for m in mlist:
        ent = state.setdefault(m, {'refuted': [], 'done': False})
        if ent['done']:
            continue
        def orc(g, m=m):
            if t_of(g) > 0: return 0
            if g.bit_count() < m: return 0
            if DOM and maxdeg(g) == N - 1: return 0
            return None
        cands = [g for g in levels[m] if t_of(g) == 0]
        E = BEngine(N, S, info, orc, sb)
        E.deadline = deadline
        ts = time.time()
        bad = False
        KW = int(os.environ.get('KW', '1000'))       # keep-window: facts kept up to e(K) + KW edges (sound)
        for K in ent['refuted']:                      # replay earlier refutations as facts
            r2, _ = E.run(K, 0, K.bit_count() + KW, 10 ** 7, True)
            if r2 == 'conflict': bad = True; break
            if r2 == 'abort': print('  abort while replaying facts'); return
        if bad:
            ent['done'] = True
            print(f'  m={m}: facts contradictory -> scenario impossible', flush=True)
            continue
        timed_out = False
        for rnd in range(2):
            for K in cands:
                if E.val.get(K) == 0: continue
                if time.time() > deadline or mem()[1] > 1800: timed_out = True; break
                r, size = E.run(K, 1, 10 ** 9, 10 ** 6, False)
                how = 'prop'
                if r != 'conflict' and rnd == 1:
                    ok, tree = refute(E, [(K, 1)], depth, {'top': top, 'budget': budget})
                    if ok: r = 'conflict'; how = f'lookahead {tree_size(tree)}'
                if r == 'conflict':
                    r2, _ = E.run(K, 0, K.bit_count() + KW, 10 ** 7, True)
                    if r2 == 'abort': timed_out = True; break
                    if K not in ent['refuted']: ent['refuted'].append(K)
                    if r2 == 'conflict':
                        print(f'  m={m}: base conflict after K := 0 -> scenario impossible', flush=True)
                        ent['done'] = True; break
                    if how != 'prop':
                        print(f'   m={m} K={K} degs={sorted([a.bit_count() for a in decode(N, K)], reverse=True)} '
                              f'refuted by {how} ({time.time()-ts:.0f}s)', flush=True)
                with open(stf + '.tmp', 'wb') as fh: pickle.dump(state, fh)
                os.replace(stf + '.tmp', stf)
            if timed_out or ent['done']: break
            open_ = [K for K in cands if E.val.get(K) != 0]
            if not open_:
                ent['done'] = True; break
        open_ = [K for K in cands if E.val.get(K) != 0]
        if not ent['done'] and not open_ and not timed_out:
            ent['done'] = True
        with open(stf + '.tmp', 'wb') as fh: pickle.dump(state, fh)
        os.replace(stf + '.tmp', stf)
        print(f'  m={m}: {len(cands)} candidates, refuted {len(ent["refuted"])}, open {0 if ent["done"] else len(open_)}'
              f'{" (time limit)" if timed_out else ""} ({time.time()-ts:.0f}s, infos {len(info)}) mem {mem()}', flush=True)
        if not ent['done']:
            allok = False
            if not timed_out:
                print('    open:', [(K, sorted([a.bit_count() for a in decode(N, K)], reverse=True)) for K in open_[:8]])
        if timed_out: break
    if len(info) > n0 + 5000 and len(info) < 650000 and mem()[1] < 1500:
        save_cache(N, info)
    print(f'RESULT T=1 (11,9) m in {mlist}: {"ALL REFUTED" if allok else "not finished"} ({time.time()-t0:.0f}s) mem {mem()}', flush=True)

if __name__ == '__main__':
    main()
