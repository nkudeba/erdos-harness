import sys, pickle
sys.path.insert(0, '.')
import numpy as np
from canon import decode
from describe import describe
d = np.load('data_n9.npz'); codes = [int(c) for c in d['codes']]
st = pickle.load(open('tc/rstate_k10_S9.pkl', 'rb'))
done = st.get(('partial', 4, 9), set())
for c in codes:
    adj = decode(9, c)
    if [a.bit_count() for a in adj].count(0) == 3 and c.bit_count() == 9:
        print('done' if c in done else 'OPEN', c, describe(9, c))
