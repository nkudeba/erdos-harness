import sys, pickle
sys.path.insert(0, '.')
from canon import decode
from describe import describe
st = pickle.load(open('tc/ystate_n10_S9.pkl', 'rb'))
ent = st[('g1',)]
for K in pickle.load(open('tc/t1_open_m9.pkl', 'rb')):
    r = 'refuted' if K in ent['refuted'] else ent['open'].get(K)
    print(r, K, describe(10, K))
