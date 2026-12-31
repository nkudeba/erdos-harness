import sys, os, time, pickle
sys.path.insert(0, '.'); sys.path.insert(0, 'tc')
from bengine import BEngine
from canon import decode
from cache4 import load_cache
from memutil import mem
from describe import describe
N = 10; S = 9
def niso(g): return sum(1 for a in decode(N, g) if a == 0)
t0 = time.time()
levels = pickle.load(open('tc/levels_n10_L9.pkl', 'rb'))
info = load_cache(N)
TAG = os.environ.get('TAG', '')
st = pickle.load(open(f'tc/t1_k11_{TAG}_state.pkl' if TAG else 'tc/t1_k11_state.pkl', 'rb'))
m = 9
memo = {}
def t_of(g):
    t = memo.get(g)
    if t is None: t = niso(g); memo[g] = t
    return t
sb = lambda g: 4 if t_of(g) == 1 else (3 if t_of(g) == 2 else S)
orc = lambda g: 0 if (t_of(g) > 0 or g.bit_count() < m) else None
E = BEngine(N, S, info, orc, sb)
for K in st[m]['refuted']:
    r, _ = E.run(K, 0, K.bit_count() + int(os.environ.get('KW', '1000')), 10**7, True); assert r == 'ok', r
cands = [g for g in levels[m] if t_of(g) == 0]
op = [K for K in cands if E.val.get(K) != 0]
print(len(op), 'open', f'({time.time()-t0:.0f}s, trail {len(E.trail)}) mem {mem()}')
for K in op:
    print(K, sorted([a.bit_count() for a in decode(N, K)], reverse=True), describe(N, K))
pickle.dump(op, open(f'tc/t1_open_m9_{TAG}.pkl' if TAG else 'tc/t1_open_m9.pkl', 'wb'))
