import sys, pickle
n = int(sys.argv[1]); S = int(sys.argv[2])
st = pickle.load(open(f'tc/state_n{n}_S{S}.pkl', 'rb'))
for k in sorted(st, key=str):
    v = st[k]
    print(k, v[0], (len(v[1]) if v[1] else 0), 'log', len(v[2]))
