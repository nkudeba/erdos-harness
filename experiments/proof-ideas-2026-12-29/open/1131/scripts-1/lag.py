import numpy as np

def legendre_orthonormal(x, n):
    """Return P (n x len(x)) with P[m,k] = p_m(x_k) orthonormal Legendre on [-1,1], and derivatives."""
    x = np.asarray(x, dtype=float)
    N = len(x)
    P = np.zeros((n, N)); D = np.zeros((n, N))
    P[0] = 1.0
    if n > 1:
        P[1] = x
        D[1] = 1.0
    for m in range(1, n - 1):
        P[m + 1] = ((2 * m + 1) * x * P[m] - m * P[m - 1]) / (m + 1)
        D[m + 1] = ((2 * m + 1) * (P[m] + x * D[m]) - m * D[m - 1]) / (m + 1)
    s = np.sqrt((2 * np.arange(n) + 1) / 2.0)[:, None]
    return P * s, D * s

def I_and_grad(x):
    n = len(x)
    A, Ad = legendre_orthonormal(x, n)
    C = np.linalg.inv(A)  # rows: nodes, cols: degrees
    I = np.sum(C * C)
    M = C @ C.T @ C  # n x n (node, degree)
    g = -2.0 * np.einsum('jm,mj->j', M, Ad)
    return I, g

def I_only(x):
    n = len(x)
    A, _ = legendre_orthonormal(x, n)
    C = np.linalg.inv(A)
    return np.sum(C * C)

def lobatto(n):
    # +-1 and zeros of P'_{n-1}
    from numpy.polynomial import legendre as L
    c = np.zeros(n); c[-1] = 1
    dc = L.legder(c)
    r = L.legroots(dc)
    return np.concatenate([[-1.0], np.sort(r), [1.0]])

def gauss(n):
    from numpy.polynomial import legendre as L
    return L.leggauss(n)

def minimize_sym(n, x0=None, iters=2000, tol=1e-13, fix_ends=None, verbose=False):
    """BFGS on full node vector, clipped to [-1,1]."""
    if x0 is None:
        x0 = lobatto(n)
    x = np.array(x0, float)
    # parametrize by theta to keep in [-1,1]: x = cos(t)? use direct with projection
    I, g = I_and_grad(x)
    H = np.eye(n) * 1e-3
    for it in range(iters):
        p = -H @ g
        # project: if at boundary and direction outward, zero it
        t = 1.0
        while True:
            xn = np.clip(x + t * p, -1, 1)
            In, gn = I_and_grad(xn)
            if In <= I + 1e-4 * t * (g @ p) or t < 1e-12:
                break
            t *= 0.5
        s = xn - x; y = gn - g
        # active set: nodes at boundary with gradient pointing out
        if s @ y > 1e-20:
            rho = 1.0 / (s @ y)
            V = np.eye(n) - rho * np.outer(s, y)
            H = V @ H @ V.T + rho * np.outer(s, s)
        x, I, g = xn, In, gn
        act = ((x <= -1) & (g > 0)) | ((x >= 1) & (g < 0))
        gfree = g.copy(); gfree[act] = 0
        if np.max(np.abs(gfree)) < tol:
            break
        if verbose and it % 100 == 0:
            print(it, I, np.max(np.abs(gfree)))
    return x, I, g
