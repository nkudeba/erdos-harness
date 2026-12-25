"""Examples for Conjecture 18 of arXiv:2612.33660v1.  Parts B and A are exact (rational arithmetic), part C is numerical.

Run:  python counterexamples.py        (standard library only, about 30 seconds)

B is the counterexample (Theorem 7 in RESULTS.md).  A is a remark on the wording of the hypotheses.
C is a natural profile of the same kind as B, computed with 400-digit decimals; nothing is proved about it.

Behind-first rule: in every round the players pick in increasing order of current gain, ties by index.
D_R = largest minus smallest gain after R rounds.  M = n R.  Last spread = v[M-n] - v[M-1].
"""
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as F


def final_range(v, n):
    gain = [F(0)] * n
    for start in range(0, len(v), n):
        order = sorted(range(n), key=lambda i: (gain[i], i))
        for place, player in enumerate(order):
            gain[player] += v[start + place]
    return max(gain) - min(gain)


def check_values(v):
    assert v[-1] > 0 and all(x > y for x, y in zip(v, v[1:])), "values must be positive and strictly decreasing"


# ---------------------------------------------------------------- A. one valuable first item
def star(n, R):
    """v_k = a_M w(k) + f_r(k/M) with a_M = 1, w = (1, 0, 0, ...), f_r(x) = 1 - x."""
    M = n * R
    return [F(1 if k == 0 else 0) + 1 - F(k, M) for k in range(M)]


def part_a():
    print("A. v_k = 1 - k/M, plus 1 for the first item.  Ratio D_R / (last spread)")
    print("   claim: ratio = R + 2 for n = 2, and ratio >= R/(n-1) for every n >= 2, R >= 2")
    for n in (2, 3, 4, 5, 10):
        row = []
        for R in (2, 3, 10, 40, 160):
            v = star(n, R)
            check_values(v)
            ratio = final_range(v, n) / (v[-n] - v[-1])
            assert ratio >= F(R, n - 1)
            if n == 2:
                assert ratio == R + 2
            row.append(f"R={R}: {float(ratio):.2f}")
        print(f"   n={n:2d}  " + "  ".join(row))


# ---------------------------------------------------------------- B. a convex C^1 profile, flat at the end
def integral(pieces, y):
    """Integral over [0, y] of the piecewise linear function with pieces (lo, hi, value at lo, value at hi)."""
    total = F(0)
    for lo, hi, a, b in pieces:
        if y > lo:
            t = min(y, hi) - lo
            total += a * t + (b - a) * t * t / (2 * (hi - lo))
    return total


def values(pieces, n, R):
    """v_k = f(k/M) with f(1-y) = 1 + integral of psi over [0, y], so f' (1-y) = -psi(y)."""
    M = n * R
    return [1 + integral(pieces, 1 - F(k, M)) for k in range(M)]


def flat_profile(n, stages):
    """psi = eps_j on [z_{j+1} + w_j, z_j], linear from eps_{j+1} to eps_j on [z_{j+1}, z_{j+1} + w_j].

    eps_j = 2^(-j^2), z_0 = 1, R_j = ceil(3/z_j), w_j = 1/(n R_j), z_{j+1} = rho_j/R_j with rho_j in {1, 2}:
    rho_j = 2 if, in the game with R_j rounds, the range before the last two rounds is at least half a
    round spread, and rho_j = 1 otherwise.  Rounds before the last two do not depend on rho_j.
    The infinite construction is cut after `stages` stages; below the last knot psi is linear down to psi(0) = 0.
    The cut does not touch a game with M picks if the last knot is at most 1/M, because all picks have y >= 1/M.
    """
    z, upper, games = F(1), [], []
    for j in range(stages):
        eps, nxt = F(1, 2 ** (j * j)), F(1, 2 ** ((j + 1) ** 2))
        R = -((-3 * z.denominator) // z.numerator)
        M = n * R
        early = values([(F(0), z, eps, eps)] + upper, n, R)[: n * (R - 2)]
        rho = 2 if final_range(early, n) >= (n - 1) * eps / M / 2 else 1
        z_new, w = F(rho, R), F(1, M)
        upper = [(z_new, z_new + w, nxt, eps), (z_new + w, z, eps, eps)] + upper
        z = z_new
        games.append((R, rho, eps / nxt))
    return [(F(0), z, F(0), nxt)] + upper, games


def part_b():
    print("B. convex C^1 profile, f' < 0 on [0,1), f'(1) = 0, no singular part (w = 0)")
    print("   claim: in the game of stage j the ratio is at least eps_j/(2 eps_{j+1}) - 2 = 4^j - 2")
    for n in (2, 3, 5):
        pieces, games = flat_profile(n, 14)
        last_knot, row = pieces[0][1], []
        for R, rho, step in games[:6]:
            assert last_knot <= F(1, n * R), "the cut must not affect this game"
            v = values(pieces, n, R)
            check_values(v)
            d = [x - y for x, y in zip(v, v[1:])]
            assert all(x >= y for x, y in zip(d, d[1:])), "convex"
            ratio = final_range(v, n) / (v[-n] - v[-1])
            assert ratio >= step / 2 - 2
            row.append(f"R={R}: {float(ratio):.4g}")
        print(f"   n={n}  " + "  ".join(row) + f"   (rho_j = {sorted({g[1] for g in games})} in all 14 stages)")


# ---------------------------------------------------------------- C. a natural profile, numerical only
def part_c():
    getcontext().prec = 400
    print("C. f(x) = exp(-2/(1-x)), numerical, not a proof.  log10 of D_R / (last spread)")
    for n in (2, 3, 5):
        row = []
        for R in (10, 20, 40, 80, 120):
            M = n * R
            v = [(Dec(-2 * M) / (M - k)).exp() for k in range(M)]
            gain = [Dec(0)] * n
            for start in range(0, M, n):
                order = sorted(range(n), key=lambda i: (gain[i], i))
                for place, player in enumerate(order):
                    gain[player] += v[start + place]
            ratio = (max(gain) - min(gain)) / (v[-n] - v[-1])
            row.append(f"R={R}: {float(ratio.log10()):.1f}")
        print(f"   n={n}  " + "  ".join(row))


if __name__ == "__main__":
    part_b()
    part_a()
    part_c()
    print("all assertions passed")
