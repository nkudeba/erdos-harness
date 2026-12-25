"""Published explicit point sets on the sphere, implemented from the cited pages.

tz(n)         TerracedZonal0, Kabra et al., arXiv:2611.15783, Algorithms 1a and 1b: any n >= 3
spiral(n)     generalized spiral (Rakhmanov-Saff-Zhou, Bauer), arXiv:1607.04590 section 2: any n
fib(n)        Fibonacci lattice, golden angle, half-step heights: any n
zonal(n)      Leopardi's recursive zonal equal-area centre points, with his collar twist: any n
diamond(n)    deterministic Diamond-type rings of 4j points, arXiv:2609.27708 section 2: any n >= 4
eqico(n)      equal-area icosahedral points, arXiv:1607.04590 section 2: n = 10T + 2. The map formula printed there did not
              preserve area in my check, so three exact equal-area maps are used: icoO is Snyder's azimuthal one (rays from
              the face centre), icoM and icoV take the rays from the edge midpoint and from the vertex.
sac(n)        spherical area coordinates on the icosahedron, Hamilton, arXiv:2107.11265, one level: n = 10T + 2
sac3(n)       the same after a first (1,1) level: n = 30T + 2

    python rivals.py p32,p31,tz,icoV,spiral 972,2000,4352      # c(n) on one scorer; "best" is the lowest energy in print
"""
import math
import numpy as np

CSTEP = math.log(1 + math.exp(-math.pi * math.sqrt(3)))


def terraces(n, cstep=CSTEP, cstretch=0.25):
    """Stage 1: ring populations by the Potts dynamic program, then the count repair of Appendix C.2."""
    cap, h0 = math.acos(1 - 2 / n), math.sqrt(2 * math.pi * math.sqrt(3) / n)
    K = max(1, round((math.pi - 2 * cap) / h0))
    dz = -np.diff(np.cos(cap + np.arange(K + 1) / K * (math.pi - 2 * cap)))
    y = (n - 2) * dz / dz.sum()
    base = np.maximum(1, np.rint(y)).astype(int)
    w = max(20, round(0.65 * n ** (1 / 3)))
    off = np.arange(-w, w + 1)
    W = len(off)

    def psi(m, yk):
        m = np.asarray(m, float)
        with np.errstate(divide="ignore", invalid="ignore"):
            return np.where(m >= 1, cstretch * (m - yk) ** 2 / (yk ** (1 / 3) * np.maximum(m, 1) ** (2 / 3)), np.inf)

    D = psi(base[0] + off, y[0])
    back = np.zeros((K, W), int)
    for k in range(1, K):
        j = int(np.argmin(D))
        new = np.full(W, D[j] + cstep * (y[k - 1] + y[k]) / 2)
        back[k] = j
        i = np.arange(W)
        o = i + base[k] - base[k - 1]
        ok = (o >= 0) & (o < W)
        stay = np.full(W, np.inf)
        stay[ok] = D[o[ok]]
        b = stay < new
        new[b] = stay[b]
        back[k][b] = o[b]
        D = new + psi(base[k] + off, y[k])
    i = int(np.argmin(D))
    m = np.zeros(K, int)
    for k in range(K - 1, -1, -1):
        m[k] = base[k] + off[i]
        i = back[k, i]
    while m.sum() != n - 2:
        diff = n - 2 - int(m.sum())
        s = 1 if diff > 0 else -1
        cut = [0] + [k for k in range(1, K) if m[k] != m[k - 1]] + [K]
        moves = []
        for t in range(len(cut) - 1):
            a, b = cut[t], cut[t + 1]
            if b - a <= abs(diff) and m[a] + s >= 1:
                moves.append((float((psi(m[a:b] + s, y[a:b]) - psi(m[a:b], y[a:b])).sum()) / (b - a), a, b, m[a] + s))
            if t + 2 < len(cut):
                if cut[t + 2] - b > 1 and 0 < (m[a] - m[b]) * s <= abs(diff):
                    moves.append((float(psi(m[a], y[b]) - psi(m[b], y[b])) / abs(m[a] - m[b]), b, b + 1, m[a]))
                if b - a > 1 and 0 < (m[b] - m[a]) * s <= abs(diff):
                    moves.append((float(psi(m[b], y[b - 1]) - psi(m[a], y[b - 1])) / abs(m[a] - m[b]), b - 1, b, m[b]))
        if not moves:
            moves = [(0, a, a + 1, m[a] + s) for a, b in zip(cut, cut[1:]) if b - a >= 2][:1] or [(0, K // 2, K // 2 + 1, m[K // 2] + s)]
        _, a, b, v = min(moves)
        m[a:b] = v
    return m


def tz(n, cstep=CSTEP, relax=4):
    if n < 3:
        return np.array([[0, 0, 1.0], [0, 0, -1.0]])[:n]
    m = terraces(n, cstep)
    K = len(m)
    above = 1 + np.cumsum(m) - m
    below = 1 + m.sum() - np.cumsum(m)
    z0 = (below - above) / (n - 1)
    z = z0.copy()
    lcm = lambda a, b: a // math.gcd(a, b) * b
    al = [0.0]
    for k in range(1, K):
        al.append((al[-1] + 0.5 / lcm(int(m[k - 1]), int(m[k]))) % 1)
    al = np.array(al)
    for _ in range(relax):
        xi = 0.5 * np.log((1 - z) / (1 + z))
        g = np.zeros(K)
        for a in range(K):
            for b in range(a + 1, min(K, a + 7)):
                L = lcm(int(m[a]), int(m[b]))
                e = L * (xi[a] - xi[b])
                if e <= -36:
                    continue
                r, c = math.exp(e), math.cos(2 * math.pi * ((L * (al[a] - al[b])) % 1))
                F = float(m[a]) * float(m[b]) * r * (r - c) / (1 - 2 * r * c + r * r)
                g[b] += F
                g[a] -= F
        new = z0 + 2 * g / (m * (n - 1))
        if new[0] < 1 and new[-1] > -1 and (np.diff(new) < 0).all():
            z = new
    P = [[[0, 0, 1.0]]]
    for k in range(K):
        f = 2 * math.pi * (np.arange(m[k]) / m[k] + al[k])
        r = math.sqrt(1 - z[k] ** 2)
        P.append(np.stack([r * np.cos(f), r * np.sin(f), 0 * f + z[k]], 1))
    return np.concatenate(P + [[[0, 0, -1.0]]])


def spiral(n):
    z = 1 - (2 * np.arange(1, n + 1) - 1) / n
    t = math.sqrt(n * math.pi) * np.arccos(z)
    s = np.sqrt(1 - z * z)
    return np.stack([s * np.cos(t), s * np.sin(t), z], 1)


def fib(n):
    k = np.arange(n)
    z = 1 - (2 * k + 1) / n
    t = k * math.pi * (3 - math.sqrt(5))
    s = np.sqrt(1 - z * z)
    return np.stack([s * np.cos(t), s * np.sin(t), z], 1)


def zonal(n):
    cap = math.acos(1 - 2 / n)
    C = max(1, round((math.pi - 2 * cap) / math.sqrt(4 * math.pi / n)))
    edge = np.cos(cap + np.arange(C + 1) / C * (math.pi - 2 * cap))
    ideal = (edge[:-1] - edge[1:]) * n / 2
    m, d = [], 0.0
    for v in ideal:
        r = math.floor(v + d + 0.5)
        d += v - r
        m.append(r)
    top = 1 + np.concatenate([[0], np.cumsum(m)])
    colat = np.arccos(1 - 2 * top / n)
    P, off = [[[0, 0, 1.0]]], 0.0
    for c, q in enumerate(m):
        t = (colat[c] + colat[c + 1]) / 2
        f = 2 * math.pi * ((np.arange(q) + 0.5) / q + off)
        P.append(np.stack([math.sin(t) * np.cos(f), math.sin(t) * np.sin(f), 0 * f + math.cos(t)], 1))
        if c + 1 < C:
            u = m[c + 1]
            off = (off + (1 / u - 1 / q) / 2 + math.gcd(q, u) / (2 * q * u)) % 1
    return np.concatenate(P + [[[0, 0, -1.0]]])


def diamond(n):
    M = int(math.sqrt(n / 4))
    P = []
    for j in range(1, 2 * M):
        k = min(j, 2 * M - j)
        q = 4 * k if k < M else n - 4 * M * (M - 1)
        z = (1 - 4 * k * k / n if k < M else 0.0) * (1 if j < M else -1)
        f = 2 * math.pi * np.arange(q) / q
        r = math.sqrt(1 - z * z)
        P.append(np.stack([r * np.cos(f), r * np.sin(f), 0 * f + z], 1))
    return np.concatenate(P)


def unit(v):
    return v / np.linalg.norm(v, axis=-1, keepdims=True)


def icosahedron():
    g = (1 + 5 ** .5) / 2
    V = unit(np.array([[s, t * g, 0] for s in (1, -1) for t in (1, -1)] + [[0, s, t * g] for s in (1, -1) for t in (1, -1)]
                      + [[t * g, 0, s] for s in (1, -1) for t in (1, -1)], float))
    return V, faces(V, .4)


def faces(V, c):
    """triangles i, j, k of mutual neighbours, counterclockwise from outside"""
    A = V @ V.T > c
    F = []
    for i in range(len(V)):
        for j in range(i + 1, len(V)):
            for k in range(j + 1, len(V)):
                if A[i, j] and A[j, k] and A[i, k]:
                    F.append((i, j, k) if np.linalg.det(V[[i, j, k]]) > 0 else (i, k, j))
    return F


def loeschian(T):
    """(h, k) with h >= k >= 0 and h^2 + hk + k^2 = T, k smallest"""
    for k in range(int(math.sqrt(T / 3)) + 1):
        h = round((-k + math.sqrt(4 * T - 3 * k * k)) / 2)
        if h * h + h * k + k * k == T:
            return h, k
    return None


def bary(T):
    """barycentric weights of the lattice points in the closed triangle 0, (h,k), (-k,h+k)"""
    h, k = loeschian(T)
    x, y = np.mgrid[-k:h + 1, 0:h + k + 1].reshape(2, -1)
    a, b = x * (h + k) + y * k, y * h - x * k
    W = np.stack([T - a - b, a, b], 1)
    return W[(W >= 0).all(1)]


def assemble(V, F, T, place):
    """vertices once, edge points once, inner points of every face"""
    W = bary(T)
    P, seen = [V], set()
    zero = (W == 0).sum(1)
    inner = W[zero == 0] / T
    for f in F:
        if len(inner):
            P.append(place(V[list(f)], inner))
        for e in range(3):
            i, j = f[(e + 1) % 3], f[(e + 2) % 3]
            if (min(i, j), max(i, j)) not in seen:
                seen.add((min(i, j), max(i, j)))
                on = W[(zero == 1) & (W[:, e] == 0)] / T
                if len(on):
                    P.append(place(V[list(f)], on))
    return np.concatenate(P)


def polar(X, Y, Z, f, t):
    """equal-area map of a flat triangle XYZ: the point X + f (D - X), where D is on YZ and XYD has t of the area"""
    S = 2 * np.arctan2(np.linalg.det([X, Y, Z]), 1 + X @ Y + Y @ Z + Z @ X)
    N = unit(Z - Y * (Y @ Z))
    T = np.tan(t * S / 2)
    # tan(area/2) = X.(Y x D) / (1 + X.Y + Y.D + D.X), with D = cos(q) Y + sin(q) N, solved for tan(q/2)
    q = 2 * np.arctan(T * (1 + X @ Y) / (X @ np.cross(Y, N) - T * (X @ N)))
    D = np.cos(q)[:, None] * Y + np.sin(q)[:, None] * N
    d = D @ X
    z = 1 - f * f * (1 - d)
    return z[:, None] * X + np.sqrt(np.maximum(0, 1 - z * z))[:, None] * unit(D - d[:, None] * X)


def equalarea(V, W, apex="O"):
    """exact equal-area map of an equilateral face in its six right triangles O (centre), M (edge midpoint), vertex;
    apex O is Snyder's azimuthal map"""
    out, todo = np.zeros((len(W), 3)), np.ones(len(W), bool)
    O = unit(V.sum(0))
    for i, j, k in ((0, 1, 2), (1, 0, 2), (0, 2, 1), (2, 0, 1), (1, 2, 0), (2, 1, 0)):
        o = 3 * W[:, k]                                         # weights on O, M and vertex i
        m = 2 * (W[:, j] - W[:, k])
        w = dict(O=o, M=m, V=1 - o - m)
        s = todo & (o > -1e-9) & (m > -1e-9) & (w["V"] > -1e-9)
        if s.any():
            pts = dict(O=O, M=unit(V[i] + V[j]), V=V[i])
            x, y, z = apex, *[q for q in "OMV" if q != apex]
            f = np.clip(w[y][s] + w[z][s], 1e-15, 1)
            Y, Z, X = pts[y], pts[z], pts[x]
            if np.linalg.det([X, Y, Z]) > 0:
                out[s] = polar(X, Y, Z, f, np.clip(w[z][s] / f, 0, 1))
            else:                                               # the mirror triangle: reflect, map, reflect back
                R = np.diag([1, 1, -1.0])
                out[s] = polar(X @ R, Y @ R, Z @ R, f, np.clip(w[z][s] / f, 0, 1)) @ R
            todo &= ~s
    return out


def lexell(V, W):
    """the point whose three sub-triangles have areas W times the area of V (spherical area coordinates)"""
    S = 2 * np.arctan2(np.linalg.det(V), 1 + V[0] @ V[1] + V[1] @ V[2] + V[2] @ V[0])
    A, b = np.zeros((len(W), 3, 3)), np.zeros((len(W), 3))
    for e in range(3):
        a, c = V[(e + 1) % 3], V[(e + 2) % 3]
        t = np.tan(W[:, e] * S / 2)
        A[:, e] = np.cross(a, c) - t[:, None] * (a + c)
        b[:, e] = t * (1 + a @ c)
    return unit(np.linalg.solve(A, b[:, :, None])[:, :, 0])


def eqico(n, apex="O"):
    V, F = icosahedron()
    return assemble(V, F, (n - 2) // 10, lambda f, w: equalarea(f, w, apex))


def sac(n):
    V, F = icosahedron()
    return assemble(V, F, (n - 2) // 10, lexell)


def sac3(n):
    V, F = icosahedron()
    V = np.concatenate([V, unit(np.array([V[list(f)].sum(0) for f in F]))])
    return assemble(V, faces(V, .7), (n - 2) // 30, lexell)


def ck(n, d=10):
    return n > 2 and (n - 2) % d == 0 and loeschian((n - 2) // d) is not None


def sums(x, log=False):
    """Coulomb energy (and logarithmic energy) over pairs i < j, by row blocks from inner products"""
    x = np.asarray(x, float)
    x = x / np.sqrt((x * x).sum(1))[:, None]
    e, l, near = [], [], 9.0
    for a in range(0, len(x), 512):
        b = x[a:a + 512]
        d2 = 2.0 - 2.0 * (b @ x[a:].T)
        i = np.arange(len(b))
        d2[i, i] = 1.0
        if log:
            v = -0.5 * np.log(d2)
            l.append(float(v[:, len(b):].sum()) + 0.5 * float(v[:, :len(b)].sum()))
        d2[i, i] = np.inf
        near = min(near, float(d2.min()))
        v = 1.0 / np.sqrt(d2)
        e.append(float(v[:, len(b):].sum()) + 0.5 * float(v[:, :len(b)].sum()))
    return math.fsum(e), math.fsum(l), math.sqrt(near)


def c(n, e):
    return -(e - n * n / 2) / n ** 1.5


CBHS = 2 * math.log(2) + .5 * math.log(2 / 3) + 3 * math.log(math.sqrt(math.pi) / math.gamma(1 / 3))


def excess(n, l):
    """(E_log - E_BHS)/n over pairs i < j, the measure of arXiv:2611.15783"""
    return (l - ((.25 - math.log(2) / 2) * n * n - n * math.log(n) / 4 + CBHS / 2 * n)) / n


# lowest energies in print, Amore and Wales, arXiv:2610.08122, Tables 1-5 (later improvements change c by less than 2e-6)
BEST = {522: 129655.32240670, 762: 278703.06088150, 972: 455651.08093509, 1382: 926576.10303295, 2000: 1950575.58888456,
        2192: 2345720.993207238, 2500: 3055923.109565069, 2832: 3926824.75006776, 3182: 4963364.318860015,
        3552: 6191355.686658503, 3942: 7632893.156491106, 4352: 9311272.990970789, 5792: 16529987.43916848}


def ours(name):
    import importlib.util
    from pathlib import Path
    p = Path(__file__).resolve().parent / "programs" / f"{name}.py"
    s = importlib.util.spec_from_file_location(name, p)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m.build


RIVALS = {"tz": tz, "spiral": spiral, "zonal": zonal, "fib": fib, "diamond": diamond,
          "icoO": lambda n: eqico(n, "O") if ck(n) else None, "icoM": lambda n: eqico(n, "M") if ck(n) else None,
          "icoV": lambda n: eqico(n, "V") if ck(n) else None, "sac": lambda n: sac(n) if ck(n) else None,
          "sac3": lambda n: sac3(n) if ck(n, 30) else None}


def main(names, sizes):
    print(f"{'n':>6}  " + "  ".join(f"{p:>8}" for p in ["best"] + names))
    for n in sizes:
        row = [f"{c(n, BEST[n]):8.6f}" if n in BEST else " " * 7 + "-"]
        for p in names:
            x = RIVALS[p](n) if p in RIVALS else ours(p)(n)
            if x is None:
                row.append(" " * 7 + "-")
                continue
            x = np.asarray(x, float)
            assert x.shape == (n, 3) and np.isfinite(x).all() and abs((x * x).sum(1) - 1).max() < 1e-9, (p, n)
            e, _, near = sums(x)
            row.append(f"{c(n, e):8.6f}" + ("!" if near * math.sqrt(n) < 1 else ""))   # "!": two points almost coincide
        print(f"{n:6d}  " + "  ".join(row), flush=True)


if __name__ == "__main__":
    import sys
    main(sys.argv[1].split(","), [int(v) for v in sys.argv[2].split(",")])
