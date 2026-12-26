"""Nearest critical isoradial weights.  u_e = theta_e/3 in degrees; sqrt(3) cot u = (1+p)/(1-p).
Conditions: sum of u over the edges of a face = 120, sum of (60-u) over the edges at a vertex = 120.  0<=u<=60 (u=60: p=0)."""
import math, sys, itertools
import numpy as np
def p_of(u):
    if u < 1e-9: return 1.0
    c = math.sqrt(3)/math.tan(math.radians(u)); return (c-1)/(c+1)
def u_of(p):
    if p <= 0: return 60.0
    c = (1+p)/(1-p); return math.degrees(math.atan(math.sqrt(3)/c))
def lp(c, A, b, ub):
    """min c x, A x = b, 0<=x<=ub.  dense two-phase simplex with Bland's rule"""
    m, n = A.shape; big = np.zeros((m+n, 2*n)); big[:m, :n] = A; big[m:, :n] = np.eye(n); big[m:, n:] = np.eye(n)
    rhs = np.concatenate([b, ub]).astype(float)
    for i in range(m+n):
        if rhs[i] < 0: big[i] *= -1; rhs[i] *= -1
    M = m+n; N = 2*n; T = np.hstack([big, np.eye(M), rhs[:, None]]); bas = list(range(N, N+M))
    def run(cost, ncol):
        z = cost.copy(); z = np.append(z, 0.0)
        for i, j in enumerate(bas):
            if z[j] != 0: z -= z[j]*T[i]
        for it in range(20000):
            cand = np.where(z[:ncol] < -1e-9)[0]
            if len(cand) == 0: return -z[-1]
            j = cand[0] if it > 2000 else cand[np.argmin(z[cand])]
            col = T[:, j]; ok = np.where(col > 1e-9)[0]
            if len(ok) == 0: raise RuntimeError('unbounded')
            r = T[ok, -1]/col[ok]; mn = r.min(); i = min((bas[q], q) for q in ok[r <= mn+1e-12])[1]
            T[i] /= T[i, j]
            for q in range(M):
                if q != i and T[q, j] != 0: T[q] -= T[q, j]*T[i]
            z -= z[j]*T[i]; bas[i] = j
        raise RuntimeError('iter')
    v = run(np.concatenate([np.zeros(N), np.ones(M)]), N+M)
    if v > 1e-6: return None
    T[:, N:N+M] = 0; keep = np.ones(M, bool)
    for i in range(M):
        if bas[i] >= N:
            nz = np.where(abs(T[i, :N]) > 1e-9)[0]
            if len(nz) == 0: keep[i] = False; continue
            j = nz[0]; T[i] /= T[i, j]
            for q in range(M):
                if q != i and T[q, j] != 0: T[q] -= T[q, j]*T[i]
            bas[i] = j
    T = T[keep]; bas = [b_ for b_, k_ in zip(bas, keep) if k_]; M = len(bas)
    v = run(np.concatenate([c, np.zeros(T.shape[1]-1-n)]), N)
    x = np.zeros(T.shape[1]-1)
    for i, j in enumerate(bas): x[j] = T[i, -1]
    x = x[:n]; res = abs(A@x-b).max()
    if res > 1e-6 or x.min() < -1e-6 or (x-ub).max() > 1e-6: raise RuntimeError('LP residual %g' % res)
    return v, x
def solve(edges, faces, nv, u0, cost=None):
    """edges: list of (a,b) vertex classes; faces: list of edge-index lists; u0 initial angles"""
    m = len(edges); rows = []; rhs = []
    for v in range(nv):
        r = np.zeros(m); s = 0
        for i, (a, b) in enumerate(edges):
            d = (a == v)+(b == v); r[i] += d; s += 60*d-d*u0[i]
        rows.append(-r); rhs.append(120-s)
    for f in faces:
        r = np.zeros(m); s = 0
        for i in f: r[i] += 1; s += u0[i]
        rows.append(r); rhs.append(120-s)
    A = np.array(rows); A = np.hstack([A, -A]); b = np.array(rhs)
    ub = np.array([60-u for u in u0]+list(u0)); c = np.ones(2*m) if cost is None else np.concatenate([cost, cost])
    r = lp(c, A, b, ub)
    if r is None: return None
    v, x = r; return v, [u0[i]+x[i]-x[m+i] for i in range(m)]
def periodic(edge_list, classof, pos):
    """edge_list: representatives (p,q,label) of the edge orbits. Traces faces of the periodic planar graph."""
    # darts: (edge index, direction); rotation system by angle
    cls = sorted({classof(p) for p, q, _ in edge_list} | {classof(q) for p, q, _ in edge_list}); ci = {c: i for i, c in enumerate(cls)}
    darts = {}
    for i, (p, q, _) in enumerate(edge_list):
        for s, (a, b) in enumerate(((p, q), (q, p))):
            pa, pb = pos(a), pos(b); darts.setdefault(ci[classof(a)], []).append((math.atan2(pb[1]-pa[1], pb[0]-pa[0]), i, s, ci[classof(b)]))
    for v in darts: darts[v].sort()
    edges = [(ci[classof(p)], ci[classof(q)]) for p, q, _ in edge_list]
    seen = set(); faces = []
    for v in darts:
        for _, i, s, _ in darts[v]:
            if (i, s) in seen: continue
            f = []; cur = (i, s)
            while cur not in seen:
                seen.add(cur); f.append(cur[0]); i2, s2 = cur; w = edges[i2][1-s2]
                l = darts[w]; j = next(t for t, d in enumerate(l) if d[1] == i2 and d[2] == 1-s2)
                nx = l[(j-1) % len(l)]; cur = (nx[1], nx[2])
            faces.append(f)
    return edges, faces, len(cls)
