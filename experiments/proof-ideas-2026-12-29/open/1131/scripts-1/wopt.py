import numpy as np, sys
from lag import legendre_orthonormal

# Find symmetric W on P_{n-1} (Legendre ONB coords) with tr W = 2 minimizing max_y K(y,y)*||W K_y||^2.
# K_y coords = (p_m(y))_m ; ||W K_y||^2 = |W v_y|^2, K(y,y) = |v_y|^2.

def setup(n, M=3000):
    th = np.linspace(0, np.pi, M)
    y = np.cos(th)
    V, _ = legendre_orthonormal(y, n)  # n x M
    kd = np.sum(V * V, axis=0)
    return y, V, kd

def F_and_grad(W, V, kd, beta):
    WV = W @ V
    r = kd * np.sum(WV * WV, axis=0)  # ratio Lambda/lambda
    m = r.max()
    e = np.exp(beta * (r - m))
    s = e.sum()
    F = m + np.log(s) / beta
    p = e / s
    # dF/dW = sum_y p_y * kd_y * 2 W v v^T
    G = 2 * (WV * (p * kd)) @ V.T
    G = 0.5 * (G + G.T)
    return F, G, r.max()

def optimize(n, iters=4000, M=3000):
    y, V, kd = setup(n, M)
    # init: W = sum_i mu_i^2 K_{y_i} K_{y_i}^T for gauss nodes
    from numpy.polynomial import legendre as L
    g, mu = L.leggauss(n)
    Vg, _ = legendre_orthonormal(g, n)
    W = (Vg * mu**2) @ Vg.T
    W *= 2 / np.trace(W)
    # projected gradient with tr W = 2 (project gradient onto trace-zero)
    lr = 1e-3
    best = None
    for beta in [50, 200, 1000, 5000]:
        # simple Adam
        mW = np.zeros_like(W); vW = np.zeros_like(W)
        for it in range(iters):
            F, G, rmax = F_and_grad(W, V, kd, beta)
            G = G - np.trace(G) / n * np.eye(n)
            mW = 0.9 * mW + 0.1 * G
            vW = 0.999 * vW + 0.001 * G * G
            W = W - lr * mW / (np.sqrt(vW) + 1e-12)
            W = 0.5 * (W + W.T)
        F, G, rmax = F_and_grad(W, V, kd, beta)
        print('n', n, 'beta', beta, 'max ratio', rmax, 'n*(max-1)', n * (rmax - 1), flush=True)
    return W, y, V, kd

if __name__ == '__main__':
    n = int(sys.argv[1])
    W, y, V, kd = optimize(n, iters=int(sys.argv[2]) if len(sys.argv) > 2 else 3000)
    WV = W @ V
    r = kd * np.sum(WV * WV, axis=0)
    idx = np.argsort(-r)[:10]
    print('worst y', y[idx], r[idx])
    np.save('W_%d.npy' % n, W)
