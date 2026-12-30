import numpy as np
from lag import legendre_orthonormal, lobatto
from numpy.polynomial import legendre as L
for n in [20,40,80,160]:
    z=lobatto(n)
    A,_ = legendre_orthonormal(z, n); C = np.linalg.inv(A)   # l_k = sum_m C[k,m] p_m
    c=np.zeros(n); c[-1]=1
    w=2/(n*(n-1)*L.legval(z,c)**2)
    G=C@C.T
    th = np.linspace(0,np.pi,30001); y=np.cos(th)
    V,_ = legendre_orthonormal(y,n); kd=(V*V).sum(0); lam=1/kd
    Kzy = A.T@V    # K(z_k,y)
    # V-operator: V K_y = c sum_k w_k K(z_k,y) l_k ; coefficients a_k = w_k K(z_k,y)
    a = w[:,None]*Kzy
    full = np.einsum('ky,kj,jy->y', a, G, a)
    cc=1.0  # tr V = 2c ; take c=1
    D1 = n*n*(full - lam)
    D2 = n*n*((w[:,None]**3*Kzy**2).sum(0) - lam)
    print(n, 'V-op: sup n^2(Lam-lam)', D1.max(), 'at n*th', n*th[np.argmax(D1)], ' upper sum w^3K^2:', D2.max(), n*th[np.argmax(D2)])
