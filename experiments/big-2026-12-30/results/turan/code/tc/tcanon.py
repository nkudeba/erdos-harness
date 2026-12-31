import sys, time, random
sys.path.insert(0, '.')
from canon import canon_aut, decode, canon
import numpy as np
d = np.load('data_n9.npz'); codes = [int(c) for c in d['codes']]
random.seed(1)
t = time.time(); cnt = 0
for c in random.sample(codes, 2000):
    adj = decode(9, c) + [0]
    adj[0] |= 1 << 9; adj[9] |= 1
    canon_aut(10, adj); cnt += 1
print('canon_aut n=10', (time.time() - t) / cnt * 1e3, 'ms')
t = time.time()
for c in random.sample(codes, 2000):
    adj = decode(9, c) + [0]
    adj[0] |= 1 << 9; adj[9] |= 1
    canon(10, adj)
print('canon n=10', (time.time() - t) / 2000 * 1e3, 'ms')
