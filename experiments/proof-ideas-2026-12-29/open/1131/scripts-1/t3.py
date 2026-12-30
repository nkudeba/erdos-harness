import numpy as np
from lag import legendre_orthonormal
from numpy.polynomial import legendre as L
for n in [10,20,40,80]:
    th = np.linspace(0, np.pi, 4001); y = np.cos(th)
    V,_ = legendre_orthonormal(y, n); kd = (V*V).sum(0)
    g, mu = L.leggauss(n)
    Vg,_ = legendre_orthonormal(g, n)
    W = (Vg*mu**2) @ Vg.T
    WV = W@V; r = kd*(WV*WV).sum(0)
    print(n, np.trace(W), r.max(), y[np.argmax(r)], 'ratio at center', r[2000])
