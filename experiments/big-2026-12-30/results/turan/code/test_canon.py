import itertools, random, time
from canon import canon, leaf_code, decode, pair_list

def adj_from_bits(n, bits):
    P = pair_list(n)
    adj = [0]*n
    for k,(i,j) in enumerate(P):
        if bits >> k & 1:
            adj[i] |= 1<<j; adj[j] |= 1<<i
    return adj

def brute(n, adj):
    return max(leaf_code(n, adj, list(p)) for p in itertools.permutations(range(n)))

for n in range(1, 7):
    N = n*(n-1)//2
    t = time.time()
    seen_c = {}
    seen_b = {}
    ok = True
    for bits in range(1 << N):
        adj = adj_from_bits(n, bits)
        c = canon(n, adj)
        b = brute(n, adj)
        if c != b:
            ok = False
        seen_c[c] = 1
    print(n, 'classes', len(seen_c), 'canon==brute max for all labelled graphs:', ok, round(time.time()-t,1),'s')

# random relabelling test at n = 7..10
for n in range(7, 11):
    N = n*(n-1)//2
    bad = 0
    t = time.time()
    for trial in range(3000):
        p = random.random()
        bits = sum(1<<k for k in range(N) if random.random() < p)
        adj = adj_from_bits(n, bits)
        c = canon(n, adj)
        perm = list(range(n)); random.shuffle(perm)
        adj2 = [0]*n
        for v in range(n):
            for w in range(n):
                if adj[v]>>w & 1:
                    adj2[perm[v]] |= 1<<perm[w]
        if canon(n, adj2) != c: bad += 1
        if decode(n, c) and canon(n, decode(n, c)) != c: bad += 1
    print(n, 'random relabel failures', bad, round((time.time()-t)/6000*1e6), 'us per canon')
