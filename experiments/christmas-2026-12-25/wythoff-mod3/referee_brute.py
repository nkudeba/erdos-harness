"""Referee's independent brute force for MO 519988 (written from the post's rules, not from check_game.py).

Positions: n = 2^a 3^b, a+b = 0 mod 3. Moves: divide by 8^k, 27^k, 12^k, 18^k (k >= 1) with integer quotient,
i.e. (a,b) -> (a-3k,b), (a,b-3k), (a-2k,b-k), (a-k,b-2k). The player who announces 1 wins.

Part A: tiny board, literally on integers n with the 'announces 1 wins' rule, compared with normal play on (a,b).
Part B: box [0,N]^2 computed row by row (b ascending, a ascending): (a,b) is P iff no P-position lies
  in the same column below it, the same row left of it, on its a-2b diagonal below it, or on its b-2a diagonal below it.
  The box is closed under taking options, so every status inside it is exact.
"""
import sys
from functools import lru_cache


def part_a(L=14):
    # literal game on integers; W(n) = player to move at n (n just announced by opponent) wins.
    # n == 1: the opponent announced 1 and won -> player to move has lost.
    def val(a, b):
        return 2 ** a * 3 ** b
    pos = {val(a, b): (a, b) for a in range(L + 1) for b in range(L + 1) if (a + b) % 3 == 0}
    bases = (8, 27, 12, 18)

    @lru_cache(None)
    def W(n):
        if n == 1:
            return False
        moves = []
        for q in bases:
            p = q
            while n % p == 0:
                moves.append(n // p)
                p *= q
        if not moves:
            raise RuntimeError(f"stuck at {n} != 1: rules undefined")
        # announcing 1 wins immediately; otherwise move to a position where the opponent loses
        return any(m == 1 or not W(m) for m in moves)

    # normal play on (a,b), only terminal position (0,0)
    @lru_cache(None)
    def lost(a, b):
        opts = []
        k = 1
        while True:
            any_ = False
            for da, db in ((3 * k, 0), (0, 3 * k), (2 * k, k), (k, 2 * k)):
                if a >= da and b >= db:
                    opts.append((a - da, b - db)); any_ = True
            if not any_:
                break
            k += 1
        return all(not lost(*o) for o in opts)

    mism = 0
    for n, (a, b) in pos.items():
        if (not W(n)) != lost(a, b):
            mism += 1
    Ps = sorted((a, b) for n, (a, b) in pos.items() if not W(n))
    return mism, len(pos), Ps


def part_b(N):
    col = bytearray(N + 1)          # column a already holds a P-position (in an earlier row)
    d1 = set()                      # values a-2b already taken (f-diagonal)
    d2 = set()                      # values b-2a already taken
    P = []
    rowP = {}
    for b in range(N + 1):
        rowhas = False
        for a in range((-b) % 3, N + 1, 3):
            if rowhas:
                break               # a P-position earlier in this row attacks the rest of the row
            if col[a] or (a - 2 * b) in d1 or (b - 2 * a) in d2:
                continue
            P.append((a, b)); rowP[b] = a; rowhas = True
            col[a] = 1; d1.add(a - 2 * b); d2.add(b - 2 * a)
    return P, rowP


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 3100
    mism, npos, Ps = part_a(14)
    print(f"[A] literal integer game vs normal play, a,b<=14: {npos} positions, mismatches={mism}")
    print(f"[A] P-positions with a,b<=14: {Ps}")

    P, rowP = part_b(N)
    Pset = set(P)
    print(f"[B] box N={N}: {len(P)} P-positions found")
    # symmetry inside the box
    asym = [(a, b) for (a, b) in P if (b, a) not in Pset and a <= N and b <= N]
    print(f"[B] symmetry violations inside box: {len(asym)}")
    # rows with no P-position inside the box (their P-position, if any, has a > N)
    norow = [b for b in range(N + 1) if b not in rowP]
    print(f"[B] rows b<=N without a P-position at a<=N: {len(norow)} (first: {norow[:5]})")
    # by symmetry row b's P-position is (rowP[b], b); if row empty in box, look at column b: (b, c) in P -> (c, b)
    full = {}
    for b in range(N + 1):
        if b in rowP:
            full[b] = rowP[b]
    colP = {a: b for (a, b) in P}
    for b in norow:
        if b in colP:
            full[b] = colP[b]   # (b, colP[b]) in P -> by symmetry (colP[b], b) in P
    missing = [b for b in range(N + 1) if b not in full]
    print(f"[B] rows b<=N still unresolved after symmetry: {len(missing)} {missing[:5]}")

    # values
    def f(a, b):
        assert (a - 2 * b) % 3 == 0
        return (a - 2 * b) // 3
    vals = {}
    for (a, b) in P:
        v = f(a, b)
        assert v not in vals, ("injectivity fails", v)
        vals[v] = (a, b)
    # (T): -m appears in a row <= 3m+2. Positions (a,b) with value -m and b <= 3m+2 have a = 2b-3m <= 3m+4,
    # so they lie in the box whenever 3m+4 <= N.
    mmax = (N - 4) // 3
    badT = []
    rowoff = {}
    for m in range(1, mmax + 1):
        if -m not in vals or vals[-m][1] > 3 * m + 2:
            badT.append(m)
        else:
            a, b = vals[-m]
            rowoff[b - 3 * m] = rowoff.get(b - 3 * m, 0) + 1
    print(f"[T] m=1..{mmax}: failures={len(badT)} {badT[:10]}; row-3m distribution of -m: {dict(sorted(rowoff.items()))}")
    # Y-pairs: (x,y) in P with f >= 0. Use the full row map (P is symmetric).
    Y = []
    for y, x in full.items():
        if x >= 2 * y:
            Y.append((x, y, (x - 2 * y) // 3))
    # only trust Y-pairs with x <= N (inside box)
    Y = [t for t in Y if t[0] <= N]
    Y.sort()
    xs = [t[0] for t in Y]
    gx = min(b - a for a, b in zip(xs, xs[1:]))
    ws = sorted(t[1] + 2 * t[2] for t in Y)
    gw = min(b - a for a, b in zip(ws, ws[1:]))
    mono = all((y1 < y2) == (g1 < g2) for (_, y1, g1) in Y for (_, y2, g2) in Y if y1 != y2) if len(Y) < 3000 else None
    print(f"[G] {len(Y)} Y-pairs with x<=N; min gap in x = {gx}, min gap in w = {gw}; y-order == g-order: {mono}")
    # nonnegative values: are values 0..G all attained inside box?
    nn = sorted(v for v in vals if v >= 0)
    gmax = max(nn)
    holes = [g for g in range(gmax + 1) if g not in vals]
    print(f"[>=0] max value in box {gmax}; holes below it: {holes[:10]}")
    neg = sorted(-v for v in vals if v < 0)
    print(f"[<0] negative values in box: count {len(neg)}, all 1..{mmax} present: {set(range(1, mmax + 1)) <= set(neg)}")
    # classify every P-position with a >= b
    typ = {"Y": 0, "(3j+2i,3j+i)": 0, "other": 0}
    for (a, b) in P:
        if a < b:
            continue
        if a >= 2 * b:
            typ["Y"] += 1
        else:
            j = (2 * b - a) // 3
            i = b - 3 * j
            if 0 <= i <= 2 and a == 3 * j + 2 * i:
                typ["(3j+2i,3j+i)"] += 1
            else:
                typ["other"] += 1
    print(f"[types] P-positions with a>=b in box: {typ}")
    # first terms for OEIS searching
    print("[seq] row b -> a (b=0..40):", [full.get(b) for b in range(41)])
    nums = sorted(2 ** a * 3 ** b for (a, b) in P if a + b <= 30)
    print("[seq] smallest P-numbers 2^a3^b:", [n for n in nums][:25])
    print("[seq] x of Y-pairs:", xs[:30])
    print("[seq] y of Y-pairs:", [t[1] for t in Y][:30])
    print("[seq] w of Y-pairs:", ws[:30])
    print("[seq] f along rows b=0..40:", [f(full[b], b) for b in range(41)])
    print("[seq] row of -m, m=1..40:", [vals[-m][1] for m in range(1, 41)])


if __name__ == "__main__":
    main()
