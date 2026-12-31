import sys, os
sys.path.insert(0, '.')
import numpy as np
from solve import load
from canon import decode
m_, comp, nb = load(8)
d = np.load('data_n8.npz'); codes = [int(c) for c in d['codes']]
niso = [[a.bit_count() for a in decode(8, c)].count(0) for c in codes]
from collections import Counter
print(Counter((niso[g], int(m_[g])) for g in range(len(codes)) if niso[g] == 2 and m_[g] <= 9))
print(m_[:10], type(m_))
