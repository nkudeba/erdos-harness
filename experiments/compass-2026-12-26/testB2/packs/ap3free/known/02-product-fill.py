"""Product construction (Salem-Spencer style): {1 + a + (2s - 1) t} with A an exactly optimal 3-AP-free subset of [0, s) (s <= 41) and t over the integers with ternary digits 0 and 1, the best s for this N; then greedy filling in increasing order."""

OPT = [[0], [0, 1], [0, 1, 3], [0, 1, 3, 4], [0, 1, 3, 7, 8], [0, 1, 3, 4, 9, 10], [0, 1, 3, 4, 9, 10, 12],
       [0, 1, 3, 4, 9, 10, 12, 13], [0, 1, 5, 6, 8, 13, 14, 17, 19], [0, 1, 4, 6, 10, 15, 17, 18, 22, 23],
       [0, 1, 4, 6, 10, 15, 17, 18, 22, 23, 25], [0, 2, 3, 7, 8, 10, 19, 21, 22, 26, 27, 29],
       [0, 1, 3, 7, 8, 10, 18, 21, 22, 25, 27, 30, 31], [0, 1, 3, 7, 8, 12, 20, 22, 25, 26, 29, 31, 34, 35],
       [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39], [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40]]


def ternary(top):
    out, p = [0], 1
    while p <= top:
        out += [v + p for v in out if v + p <= top]
        p *= 3
    return out


def solve(x):
    n = x["N"]
    best = None
    for A in OPT:
        b = 2 * A[-1] + 1
        top = (n - 1 - A[-1]) // b
        if top >= 0:
            T = ternary(top)
            if best is None or len(A) * len(T) > best[0]:
                best = (len(A) * len(T), A, b, T)
    _, A, b, T = best
    S = sorted(1 + a + b * t for t in T for a in A)
    # greedy filling: F holds every value that would complete a 3-term progression with two chosen numbers
    full = (1 << (n + 1)) - 2
    M = F = D = H0 = H1 = Rv = 0

    def add(v):
        nonlocal M, F, D, H0, H1, Rv
        k = n - 2 * v
        F |= (Rv >> k) if k >= 0 else (Rv << -k)
        F |= D >> v
        F |= (H0 << (v // 2)) if v % 2 == 0 else (H1 << ((v + 1) // 2))
        F &= full
        M |= 1 << v
        Rv |= 1 << (n - v)
        D |= 1 << (2 * v)
        if v % 2 == 0:
            H0 |= 1 << (v // 2)
        else:
            H1 |= 1 << ((v - 1) // 2)

    for v in S:
        add(v)
    while True:
        free = ~(F | M) & full
        if not free:
            break
        v = (free & -free).bit_length() - 1
        add(v)
        S.append(v)
    return S
