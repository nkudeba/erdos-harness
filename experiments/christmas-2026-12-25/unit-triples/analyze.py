"""Measurements on reciprocal triples and on a cover file.
1. Parity lemma: every triple x<y<z with yz = x(y+z) has at most one odd entry (checked for all triples with x <= XMAX).
2. Prime lemma: a prime p >= 5 lies only in (p-1, p, p(p-1)) and (p, p+1, p(p+1)) (checked for p <= XMAX).
3. Balance identity on a cover of [4,N]: for S=[4,Z], sum over triples of (#even - #odd in S) = E(S) - O(S) in {0,1};
   fully-inside triples contribute >= 1, so #(triples whose only element in S is an odd smallest entry) >= #inside - 1.
4. Overflow of the cover: elements > N, signed count, spacing.
Usage: python3 analyze.py COVERFILE N [XMAX]"""
import sys, math


def divisors_of_square(c):
    f = {}
    m, p = c, 2
    while p * p <= m:
        while m % p == 0:
            f[p] = f.get(p, 0) + 2
            m //= p
        p += 1 if p == 2 else 2
    if m > 1:
        f[m] = f.get(m, 0) + 2
    ds = [1]
    for p, e in f.items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def lemmas(XMAX):
    bad = 0
    tri_of = {}
    for x in range(1, XMAX + 1):
        for d in divisors_of_square(x):
            if d < x:
                t = (x, x + d, x + x * x // d)
                if sum(v % 2 for v in t) > 1:
                    bad += 1
                for v in t:
                    if v <= XMAX:
                        tri_of.setdefault(v, []).append(t)
    print(f'parity lemma: triples with x<={XMAX} having >=2 odd entries: {bad}')
    badp = 0
    for p in range(5, XMAX + 1):
        if is_prime(p):
            got = sorted(tri_of.get(p, []))
            want = sorted([(p - 1, p, p * (p - 1)), (p, p + 1, p * (p + 1))])
            if got != want:
                badp += 1
                print('prime lemma fails at', p, got)
    print(f'prime lemma: primes 5..{XMAX} with other triples: {badp}')
    few = sorted((len(v), n) for n, v in tri_of.items() if 4 <= n <= XMAX // 2)[:12]
    print('fewest triples (count, n) among 4..XMAX/2 (all elements >= 1 allowed):', few)


def balance(cover, N):
    zs = sorted(set([10, 50, 100, 500, 1000, 5000, 10000, 20000, 40000, 80000, N]))
    zs = [z for z in zs if z <= N]
    print('Z | inside | odd-singletons s- | even-singletons s+ | pairs(oe,ee) | E-O | identity | bound floor((m-6)/3)')
    for Z in zs:
        inside = sm = sp = oe = ee = 0
        total = 0
        for t in cover:
            ins = [v for v in t if v <= Z]
            if not ins:
                continue
            ev = sum(1 for v in ins if v % 2 == 0)
            od = len(ins) - ev
            total += ev - od
            if len(ins) == 3:
                inside += 1
            elif len(ins) == 1:
                if od:
                    sm += 1
                else:
                    sp += 1
            else:
                if od:
                    oe += 1
                else:
                    ee += 1
        E = sum(1 for n in range(4, Z + 1) if n % 2 == 0)
        O = (Z - 3) - E
        m = int((math.isqrt(4 * Z + 1) - 1) // 2)
        print(Z, inside, sm, sp, (oe, ee), E - O, 'ok' if total == E - O else 'MISMATCH', (m - 6) // 3)


def overflow(cover, N):
    over = sorted(v for t in cover for v in t if v > N)
    ev = sum(1 for v in over if v % 2 == 0)
    near = [v for v in over if v <= 2 * N]
    gaps = [b - a for a, b in zip(near, near[1:])]
    print(f'overflow: {len(over)} elements > N (even {ev}, odd {len(over)-ev}); in (N,2N]: {len(near)}, '
          f'min gap there {min(gaps) if gaps else None}; max element {over[-1] if over else None}')
    ratio = [(t[1] - t[0]) / t[0] for t in cover]
    for thr in (0.01, 0.1, 0.5):
        print(f'  fraction of triples with d/c >= {thr}: {sum(1 for r in ratio if r >= thr)/len(ratio):.3f}')


if __name__ == '__main__':
    path, N = sys.argv[1], int(sys.argv[2])
    XMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
    lemmas(XMAX)
    cover = [tuple(sorted(map(int, l.split()))) for l in open(path) if l.strip()]
    balance(cover, N)
    overflow(cover, N)
