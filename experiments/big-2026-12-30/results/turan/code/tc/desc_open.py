import sys, os, pickle
sys.path.insert(0, '.')
from describe import describe
n = int(sys.argv[1]); S = int(sys.argv[2])
st = pickle.load(open(f'tc/state_n{n}_S{S}.pkl', 'rb'))
for k, v in st.items():
    if v[0] == 'open':
        print(k, [describe(n, c) for c in v[1]])
