import numpy as np, sys

def leg(m, x):
    """P_m(x), P_m'(x) via recurrence (x array)."""
    x = np.asarray(x, float)
    p0 = np.ones_like(x); p1 = x.copy()
    if m == 0:
        return p0, np.zeros_like(x)
    for k in range(1, m):
        p0, p1 = p1, ((2 * k + 1) * x * p1 - k * p0) / (k + 1)
    # p1 = P_m, p0 = P_{m-1}; derivative: (1-x^2)P_m' = m (P_{m-1} - x P_m)
    with np.errstate(divide='ignore', invalid='ignore'):
        d = m * (p0 - x * p1) / (1 - x * x)
    # endpoints
    d = np.where(np.abs(1 - x * x) < 1e-300, np.sign(x) ** (m + 1) * m * (m + 1) / 2, d)
    return p1, d

def lobatto_nodes(n):
    """n Lobatto nodes: -1, zeros of P'_{n-1}, 1 (sorted ascending)."""
    m = n - 1
    k = np.arange(1, n - 1)
    # initial guess (Chebyshev-like)
    x = -np.cos(np.pi * (k + 0.25) / (n - 0.5) * (1 - 0.5 / n) + 0.0)
    x = -np.cos(np.pi * k / (n - 1))
    for it in range(100):
        P, dP = leg(m, x)
        ddP = (2 * x * dP - m * (m + 1) * P) / (1 - x * x)
        dx = dP / ddP
        x = x - dx
        if np.max(np.abs(dx)) < 1e-15:
            break
    x = np.sort(x)
    return np.concatenate([[-1.0], x, [1.0]])

def core_quantity(n, M=None):
    z = lobatto_nodes(n)
    m = n - 1
    Pz, _ = leg(m, z)
    w = 2.0 / (n * (n - 1) * Pz ** 2)
    if M is None:
        M = 20 * n
    th = np.linspace(0, np.pi, M + 1)[1:-1]
    y = np.cos(th)
    Py, dPy = leg(m, y)
    F = Py ** 2 + (1 - y * y) * dPy ** 2 / (n * (n - 1))
    wy = 2.0 / (n * (n - 1) * F)
    om2 = ((1 - y * y) * dPy) ** 2
    best = 0; arg = None
    out = np.empty_like(y)
    for i0 in range(0, len(y), 2000):
        yy = y[i0:i0 + 2000]
        d = yy[:, None] - z[None, :]
        val = om2[i0:i0 + 2000] * np.sum((w[None, :] - wy[i0:i0 + 2000, None]) ** 2 / d ** 2, axis=1)
        out[i0:i0 + 2000] = val
    i = np.argmax(out)
    return out.max(), n * th[i], np.sum(w)

if __name__ == '__main__':
    for n in [10, 20, 50, 100, 200, 400, 800, 1600]:
        v, at, sw = core_quantity(n)
        print(n, 'sup_y omega^2 sum (w_j-w(y))^2/(y-z_j)^2 =', v, ' at n*theta =', at, ' sum w =', sw, flush=True)
