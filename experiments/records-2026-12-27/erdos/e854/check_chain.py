"""Second, independent checker for #854 witness files (lines "K G x"). Different code path from check_gap.py:
no CRT, no gcd. For each line it tests, by trial division with every prime p <= p_K (primes by a sieve):
  1 <= x and x + G <= P_K - 1 (the gap lies inside one period, so it is a gap of the finite list in the definition),
  x and x + G have no prime factor <= p_K, and every x + i (0 < i < G) has one.
With --complete K GMAX it also demands a witness for every even g in [2, GMAX] at level K, and so certifies
F(K) >= GMAX + 2 (F(K) = least even g that is not such a gap). Refuses python -O. Prints one verdict line."""
import sys

def sieve(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]

def main():
    if not __debug__: sys.exit("REFUSED: run without -O")
    args = sys.argv[1:]
    complete = None
    if args and args[0] == "--complete":
        complete = (int(args[1]), int(args[2])); args = args[3:]
    path = args[0]
    seen = {}
    allp = sieve(2000)
    for ln, line in enumerate(open(path), 1):
        t = line.split()
        if not t: continue
        if len(t) != 3: sys.exit(f"REFUSED: line {ln} malformed")
        K, G, x = int(t[0]), int(t[1]), int(t[2])
        if K < 1 or K > len(allp) or G < 2 or G % 2: sys.exit(f"REFUSED: line {ln} bad K or G")
        ps = allp[:K]; P = 1
        for p in ps: P *= p
        if not (1 <= x and x + G <= P - 1): sys.exit(f"REFUSED: line {ln} gap not inside one period")
        def rough(y): return all(y % p for p in ps)       # True iff y has no prime factor <= p_K
        if not rough(x) or not rough(x + G): sys.exit(f"REFUSED: line {ln} endpoint has a prime factor <= p_K")
        for i in range(1, G):
            if rough(x + i): sys.exit(f"REFUSED: line {ln} x+{i} is coprime to P_K")
        seen.setdefault(K, set()).add(G)
    if complete:
        K, GMAX = complete
        miss = [g for g in range(2, GMAX + 1, 2) if g not in seen.get(K, set())]
        if miss: sys.exit(f"REFUSED: no witness at K={K} for g in {miss[:10]}{'...' if len(miss) > 10 else ''}")
        print(f"VERIFIED: every even g in [2,{GMAX}] is a gap between consecutive integers coprime to P_{K} = {allp[K-1]}#, "
              f"so F({K}) >= {GMAX + 2}  ({sum(len(v) for v in seen.values())} witness lines checked)")
    else:
        print(f"VERIFIED: {sum(len(v) for v in seen.values())} witness lines, levels {sorted(seen)}")

main()
