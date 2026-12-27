"""Independent checker for a claimed gap of length G between consecutive integers coprime to p_K#.
Reads 'p:c' pairs (one residue class of offsets per odd prime), builds x by CRT (x odd, x == -c_p mod p), then checks
from the definition: gcd(x, M) == 1, gcd(x+G, M) == 1, gcd(x+i, M) > 1 for every 0 < i < G, where M = p_K#.
Refuses: wrong prime set, a class out of range, any uncovered offset. Usage: python3 check_gap.py K G < pairs.txt
(or: python3 check_gap.py K G X  to check an explicit start x)."""
import sys
from math import gcd

def first_primes(k):
    ps, q = [], 2
    while len(ps) < k:
        if all(q % d for d in range(2, int(q ** 0.5) + 1)): ps.append(q)
        q += 1
    return ps

def main():
    assert __debug__, "run without -O"
    K, G = int(sys.argv[1]), int(sys.argv[2])
    ps = first_primes(K); M = 1
    for p in ps: M *= p
    if len(sys.argv) > 3:
        x = int(sys.argv[3])
    else:
        toks = sys.stdin.read().split()
        pairs = {}
        for t in toks:
            if ":" not in t: continue
            p, c = t.split(":"); p, c = int(p), int(c)
            if p in pairs: sys.exit("REFUSED: prime given twice")
            pairs[p] = c
        if sorted(pairs) != ps[1:]: sys.exit("REFUSED: classes must be given for exactly the odd primes up to p_K")
        x, m = 1, 2
        for p in ps[1:]:
            c = pairs[p]
            if not 0 <= c < p: sys.exit("REFUSED: class out of range")
            r = (-c) % p
            t = ((r - x) * pow(m, -1, p)) % p
            x, m = x + m * t, m * p
        assert x % M == x and m == M
    if G <= 0 or G % 2: sys.exit("REFUSED: G must be positive and even")
    if gcd(x, M) != 1 or gcd(x + G, M) != 1: sys.exit("REFUSED: endpoint not coprime to p_K#")
    for i in range(1, G):
        if gcd(x + i, M) == 1: sys.exit(f"REFUSED: x+{i} is coprime to p_K#, so the gap is shorter")
    print(f"VERIFIED: x={x} and x+{G} are consecutive integers coprime to p_{K}# = {ps[-1]}#; gap {G}")

main()
