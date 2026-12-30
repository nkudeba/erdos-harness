import numpy as np
from lag import *

def kernel_mat(x):
    n = len(x)
    A, _ = legendre_orthonormal(x, n)
    return A.T @ A, A

for n in [10, 20, 40]:
    xo, Io, _ = minimize_sym(n, iters=3000)
    for name, x in [('lob', lobatto(n)), ('opt', xo), ('gauss', gauss(n)[0])]:
        K, A = kernel_mat(x)
        lam = 1/np.diag(K)
        G = np.linalg.inv(K)
        I = np.trace(G)
        # weights: try w = lam, and w = diag(G) (=||l_k||^2), and interpolatory quad weights
        C = np.linalg.inv(A)
        wq = C[:, 0] * np.sqrt(2)  # int l_k
        out = [name, n, 'I', I, 'n(2-I)', n*(2-I), 'sum lam', lam.sum(), 'n(2-sumlam)', n*(2-lam.sum())]
        for wn, w in [('lam', lam), ('diagG', np.diag(G)), ('quad', wq)]:
            L = np.diag(w)
            M = L @ K @ L - L
            ev = np.linalg.eigvalsh(M)
            pos = ev[ev > 0].sum()
            out += [wn, 'bound', w.sum() - pos, 'npos', (ev > 1e-12).sum()]
        print(out)
