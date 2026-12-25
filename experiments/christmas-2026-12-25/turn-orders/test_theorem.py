"""Tests of the theorems in RESULTS.md.  Exact integers in part 1, 50-digit decimals in part 2.  Run: python test_theorem.py

Part 1.  Random games.  In each round the values are only required to be weakly decreasing; rounds are unrelated;
ties between players are broken at random.  Checked after every round r, with spread d and smallest gap g:
    |D - d| <= D' <= max(d, D - g)                                       (Lemma 1)
    D_R <= max over r of ( d_r - g_{r+1} - ... - g_{R-1} )               (Theorem 2)
    D_R <= max over r of ( m^(5/2) d_r - m^(-3/2)/2 (d_{r+1} + ... + d_{R-1}) ), m = n/2     (Theorem 6)
Part 2.  The nine profiles on which the paper tested the law: largest D_R/(last spread) over a range of R,
and the bound of Theorem 2 divided by the last spread.
Part 3.  Lemma 3, steps 1 and 2, in floating point: whenever H(p) > S/Lam, then R <= rho p, and q <= Q if a >= 1.
Part 4.  Theorem 8: profiles that are only non-increasing and C^1, with a flat stretch or f' = 0 before the end.
"""
import math
import random
from decimal import Decimal as Dec, getcontext

getcontext().prec = 50


def one_round(gain, w, rng):
    order = sorted(range(len(gain)), key=lambda i: (gain[i], rng.random()))
    for place, i in enumerate(order):
        gain[i] += w[place]


def part1(games=60000):
    rng, rounds, tight = random.Random(20261225), 0, 0
    for _ in range(games):
        n, R = rng.randint(2, 7), rng.randint(1, 12)
        top = rng.choice([1, 2, 5, 30, 1000])
        shrink = rng.choice([1, 1, 2, 3])
        gain, D, ds, gs = [0] * n, 0, [], []
        for r in range(R):
            size = max(1, top // shrink ** r)
            w = sorted((rng.randint(-size, size) for _ in range(n)), reverse=True)
            if rng.random() < 0.3:                      # equally spaced rounds, the extreme case
                step = rng.randint(0, size)
                w = [-step * i for i in range(n)]
            d, g = w[0] - w[-1], min(a - b for a, b in zip(w, w[1:]))
            one_round(gain, w, rng)
            new = max(gain) - min(gain)
            assert abs(D - d) <= new <= max(d, D - g)
            D = new
            ds.append(d)
            gs.append(g)
            bound = max(ds[q] - sum(gs[q + 1:]) for q in range(r + 1))
            assert D <= bound
            tight += D == bound
            m = n / 2
            soft = max(m ** 2.5 * ds[q] - 0.5 * m ** -1.5 * sum(ds[q + 1:]) for q in range(r + 1))
            assert D <= soft + 1e-9 * (1 + abs(soft))
            rounds += 1
    print(f"part 1: {rounds} rounds in {games} games, no violation; Theorem 2 holds with equality in {tight}")


def profiles():
    one, pi = Dec(1), Dec("3.14159265358979323846264338327950288419716939937510582")

    def cos(x):
        total, term, k = one, one, 0
        while abs(term) > Dec(10) ** -55:
            k += 2
            term = -term * x * x / (k * (k - 1))
            total += term
        return total

    def of(f):
        return lambda M: [f(Dec(k) / M) for k in range(M)]

    def harmonic(M):
        v, s = [], Dec(0)
        for k in range(M, 0, -1):
            s += one / k
            v.append(s)
        return v[::-1]

    return {
        "1-x": of(lambda x: 1 - x), "1-x^2": of(lambda x: 1 - x * x), "sqrt(1-x)": of(lambda x: (1 - x).sqrt()),
        "(1-x)^2": of(lambda x: (1 - x) ** 2), "exp(-x)": of(lambda x: (-x).exp()),
        "exp(-5x)": of(lambda x: (-5 * x).exp()), "exp(-5 sqrt x)": of(lambda x: (-5 * x.sqrt()).exp()),
        "cosine": of(lambda x: (1 + cos(pi * x)) / 2), "exp. order stat.": harmonic,
    }


def part2(ns=(2, 3, 5), window=range(97, 129)):
    rng = random.Random(1)
    print(f"part 2: R = {window[0]}..{window[-1]}; for each n: largest D_R/last spread | largest bound/last spread")
    for name, make in profiles().items():
        row = []
        for n in ns:
            worst, worst_bound = Dec(0), Dec(0)
            for R in window:
                v, gain, ds, gs = make(n * R), [Dec(0)] * n, [], []
                for r in range(R):
                    w = v[n * r: n * r + n]
                    one_round(gain, w, rng)
                    ds.append(w[0] - w[-1])
                    gs.append(min(a - b for a, b in zip(w, w[1:])))
                D, tail, bound = max(gain) - min(gain), Dec(0), Dec(0)
                for d, g in zip(reversed(ds), reversed(gs)):
                    bound = max(bound, d - tail)
                    tail += g
                assert D <= bound + Dec(10) ** -40
                worst, worst_bound = max(worst, D / ds[-1]), max(worst_bound, bound / ds[-1])
            row.append(f"n={n}: {float(worst):.3f} | {float(worst_bound):.3f}")
        print(f"   {name:17s}" + "    ".join(row))


def part3(trials=4000):
    rng, hits = random.Random(3), 0
    for _ in range(trials):
        a, b, lam, R = rng.uniform(-3, 5), rng.choice([0, 0, rng.uniform(0, 4)]), rng.choice([.01, .1, .5, 2]), rng.randint(1, 300)
        H = [t ** (b - 1) * (R + 1 - t) ** (a - 1) for t in range(1, R + 1)]
        rho = 4 * math.exp(2 ** abs(a - 1) * lam)
        Q = 1 + 2 ** (a - 1) * a * lam * rho ** abs(b - 1)
        tail = 0.0
        for p in range(R, 0, -1):
            if H[p - 1] * lam > tail * (1 + 1e-9):
                hits += 1
                assert R <= rho * p
                assert a < 1 or R + 1 - p <= Q
            tail += H[p - 1]
    print(f"part 3: {hits} pairs (R, p) with H(p) > S/Lam in {trials} trials, no violation")


def part4():
    """Largest D_R/(last spread) and largest bound of Theorem 2/(last spread), exact fractions, R in three windows."""
    from fractions import Fraction as F

    def bump(x):            # f' = -(2x-1)^2: zero at 1/2, f'(1) = -1; neither convex nor concave
        return 1 - (2 * x - 1) ** 3 / 6

    def shelf(x):           # constant on [1/4, 3/4], f' = -(4x-3) after it and -4(1-4x) before it
        if x <= F(1, 4):
            return 2 + (1 - 4 * x) ** 2 / 2
        return F(2) if x <= F(3, 4) else 2 - (4 * x - 3) ** 2 / 8

    def cubic(x):           # f' = -(1-x)^2 near the end (a = 3) after a shelf on [1/4, 1/2]
        if x <= F(1, 4):
            return 1 + (1 - 4 * x) ** 2
        return F(1) if x <= F(1, 2) else 1 - smooth(x)

    def smooth(x):          # integral from 1/2 to x of (2t-1)(1-t)^2
        G = lambda t: -(1 - t) ** 3 / 3 + (1 - t) ** 4 / 2
        return G(x) - G(F(1, 2))

    print("part 4: worst D_R/last spread | worst bound/last spread, for R in 20..29, 100..104, 400..401")
    for name, f in (("f'(1/2) = 0", bump), ("shelf", shelf), ("shelf, cubic end", cubic)):
        for n in (2, 3, 5):
            row = []
            for window in (range(20, 30), range(100, 105), range(400, 402)):
                worst, wb = F(0), F(0)
                for R in window:
                    M = n * R
                    v = [f(F(k, M)) for k in range(M)]
                    assert all(x >= y for x, y in zip(v, v[1:]))
                    gain, rounds = [F(0)] * n, []
                    for r in range(R):
                        w = v[n * r: n * r + n]
                        for place, i in enumerate(sorted(range(n), key=lambda i: (gain[i], i))):
                            gain[i] += w[place]
                        rounds.append((w[0] - w[-1], min(a - b for a, b in zip(w, w[1:]))))
                    D, tail, bound = max(gain) - min(gain), F(0), F(0)
                    for d, g in reversed(rounds):
                        bound, tail = max(bound, d - tail), tail + g
                    assert D <= bound
                    worst, wb = max(worst, D / rounds[-1][0]), max(wb, bound / rounds[-1][0])
                row.append(f"{float(worst):.3f} | {float(wb):.3f}")
            print(f"   {name:17s} n={n}  " + "    ".join(row))


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
