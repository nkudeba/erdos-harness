"""Second-order Coulomb coefficient of N points on the unit sphere, negated: higher is better.

E = sum over pairs i<j of 1/|x_i - x_j|. The uniform measure gives N^2/2, and for the best configurations E - N^2/2 is
about -0.55305 N^(3/2) (conjectured, from the hexagonal lattice: 3 zeta(1/2) L_{-3}(1/2) (sqrt(3)/2)^(1/2) / sqrt(4 pi))."""
import numpy as np


def score(n, out):
    x = np.asarray(out, dtype=float)
    if x.shape != (n, 3) or not np.isfinite(x).all():
        raise ValueError("expected %d points with 3 coordinates, got shape %s" % (n, x.shape))
    r = np.linalg.norm(x, axis=1)
    if np.abs(r - 1).max() > 1e-6:
        raise ValueError("a point is off the unit sphere")
    x = x / r[:, None]
    total = 0.0
    for a in range(0, n, 512):
        d2 = 2.0 - 2.0 * (x[a:a + 512] @ x.T)
        i = np.arange(d2.shape[0])
        d2[i, a + i] = np.inf
        near = np.argwhere(d2 < 1e-6)                       # cancellation: redo close pairs exactly
        for p, q in near:
            d2[p, q] = ((x[a + p] - x[q]) ** 2).sum()
        if d2.min() <= 1e-16:
            raise ValueError("two points coincide")
        total += (1.0 / np.sqrt(d2)).sum()
    return -(total / 2 - n * n / 2) / n ** 1.5
