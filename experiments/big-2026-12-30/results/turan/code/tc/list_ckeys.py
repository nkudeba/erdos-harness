import sys, os, pickle
sys.path.insert(0, '.')
n, S = int(sys.argv[1]), int(sys.argv[2])
p = (n + 1) // 2
keys = []
for b in (0, 1):
    keys += [f'c{b}neg{m}' for m in range(p + 1, S + 1)]
    phi = pickle.load(open(f'tc/phi_n{n}_S{S}.pkl', 'rb'))
    keys += [f'c{b}pos{m}' for m in sorted(phi) if m > p]
print(','.join(keys))
