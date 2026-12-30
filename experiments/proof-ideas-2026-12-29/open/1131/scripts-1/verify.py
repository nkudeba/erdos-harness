import numpy as np
from core import leg, lobatto_nodes
from lag import legendre_orthonormal

def check(n, M=None):
    m = n - 1
    z = lobatto_nodes(n)
    Pz, _ = leg(m, z)
    w = 2.0 / (n * (n - 1) * Pz ** 2)
    if M is None:
        M = 40 * n
    th = np.linspace(0, np.pi, M + 1)
    y = np.cos(th)
    Py, dPy = leg(m, y)
    F = Py ** 2 + (1 - y * y) * dPy ** 2 / (n * (n - 1))
    res = {}
    # 1. K(y,y) formula
    if n <= 400:
        V, _ = legendre_orthonormal(y, n)
        Kd = (V * V).sum(0)
        Kf = n * n / 2 * Py ** 2 + (1 - y * y) * dPy ** 2 / 2
        res['Kformula_relerr'] = np.max(np.abs(Kd - Kf) / Kd)
        # 2. sum l_k^2/w_k = n(n-1)F/2 ; 4. S_z<=1 ; 3. Gram
        A, _ = legendre_orthonormal(z, n)
        C = np.linalg.inv(A)          # l_k = sum_m C[k,m] p_m
        Lk = C @ V                    # l_k(y) rows k
        b = (Lk ** 2 / w[:, None]).sum(0)
        res['b_formula_relerr'] = np.max(np.abs(b - n * (n - 1) / 2 * F) / b)
        S = (Lk ** 2).sum(0)
        res['max S_z'] = S.max()
        G = C @ C.T
        D = np.diag(w) - G
        ev = np.linalg.eigvalsh(D)
        res['min eig diag(w)-G'] = ev.min()
        res['rank1 check'] = np.sort(np.abs(ev))[-2] / np.abs(ev).max()
        Iz = np.trace(G); c = 2 / Iz
        res['I(z)'] = Iz; res['2-2/(2n-1)'] = 2 - 2 / (2 * n - 1)
        # 9. chain
        a = (w[:, None] * Lk ** 2).sum(0)
        Lam = c * c * np.einsum('ky,kj,jy->y', Lk, G, Lk)
        lam = 1 / Kd
        res['max (Lam - c^2 a)'] = (Lam - c * c * a).max()
        inner = th[1:-1]
        yi = y[1:-1]
        om2 = ((1 - yi ** 2) * dPy[1:-1]) ** 2
        wy = 2 / (n * (n - 1) * F[1:-1])
        R = om2 * ((w[None, :] - wy[:, None]) ** 2 / (yi[:, None] - z[None, :]) ** 2).sum(1)
        lhs = a[1:-1] - S[1:-1] ** 2 / b[1:-1]
        res['max (a - s^2/b - R/(2n(n-1)))'] = (lhs - R / (2 * n * (n - 1))).max()
        res['sup n^2 (Lam - lam)'] = (n * n * (Lam - lam)).max()
    # 5. F bounds
    s = np.sin(th)
    prod = F * (1 + n * s)
    res['inf F(1+n sin)'] = prod.min(); res['sup F(1+n sin)'] = prod.max()
    res['1/(4pi)'] = 1 / (4 * np.pi); res['144/pi'] = 144 / np.pi
    # 10. F(0)
    P0, dP0 = leg(m, np.array([0.0]))
    F0 = P0[0] ** 2 + dP0[0] ** 2 / (n * (n - 1))
    res['n*F(0)'] = n * F0; res['2/pi'] = 2 / np.pi
    # 6. W-Lip in theta: sup |w(a)-w(b)| / (|a-b|/n + 1/n^2) on a subgrid
    wth = 2 / (n * (n - 1) * F)
    idx = np.arange(0, len(th), max(1, len(th) // 800))
    ta = th[idx]; wa = wth[idx]
    num = np.abs(wa[:, None] - wa[None, :]); den = np.abs(ta[:, None] - ta[None, :]) / n + 1 / n ** 2
    res['W-Lip const'] = (num / den).max()
    # 7. omega^2/(n sin)
    with np.errstate(divide='ignore', invalid='ignore'):
        om2all = ((1 - y * y) * dPy) ** 2
        r = om2all[1:-1] / (n * s[1:-1])
    res['sup omega^2/(n sin)'] = r.max()
    # 8. gaps
    phi = np.sort(np.arccos(np.clip(z, -1, 1)))
    gaps = np.diff(phi)
    res['n*min gap'] = n * gaps.min(); res['n*max gap'] = n * gaps.max()
    res['sqrt2'] = np.sqrt(2); res['5pi n/(2n-1)'] = 5 * np.pi * n / (2 * n - 1)
    return res

if __name__ == '__main__':
    import sys
    for n in [3, 4, 5, 7, 10, 20, 50, 100, 200, 400, 1000]:
        r = check(n)
        print('n =', n)
        for k, v in r.items():
            print('   ', k, v)
