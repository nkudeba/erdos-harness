# My own check of #854 witness chains, written from the problem statement, not from the agent's checkers.
# F(k) = least even g that is not a_{i+1} - a_i for the integers 1 = a_1 < ... < a_phi = P-1 coprime to P = p_k#.
import sys
from math import gcd
def primes(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\0\0"
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
k, gmax, path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
ps = primes(2000)[:k]; P = 1
for p in ps: P *= p
seen = {}
for line in open(path):
    t = line.split()
    if not t or t[0].startswith("#"): continue
    kk, g, x = int(t[0]), int(t[1]), int(t[2])
    assert kk == k, "wrong level"
    assert 1 <= x and x + g <= P - 1, f"g={g}: outside one period"
    assert gcd(x, P) == 1 and gcd(x + g, P) == 1, f"g={g}: an endpoint shares a prime with P"
    assert all(gcd(x + i, P) > 1 for i in range(1, g)), f"g={g}: an interior point is coprime to P"
    seen[g] = x
missing = [g for g in range(2, gmax + 1, 2) if g not in seen]
assert not missing, f"no witness for {missing[:5]}"
print(f"k={k} p_k={ps[-1]}: every even g in [2,{gmax}] is a gap between consecutive integers coprime to p_k#, so F({k}) >= {gmax + 2}")
