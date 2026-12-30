import numpy as np
from lag import legendre_orthonormal, lobatto, gauss, minimize_sym
def test(z, a_mode, n):
    A,_ = legendre_orthonormal(z, n); C = np.linalg.inv(A)   # C[k,m]: l_k = sum_m C[k,m] p_m
    G = C@C.T; nl2 = np.diag(G); lam = 1/(A*A).sum(0)
    if a_mode=='design': a = np.sqrt(lam/nl2)
    elif a_mode=='one': a = np.ones(n)
    elif a_mode=='lam/nl2': a = lam/nl2
    W = C.T @ np.diag(a) @ C   # operator in Legendre coords: sum a_k c_k c_k^T
    W *= 2/np.trace(W)
    th = np.linspace(0,np.pi,20001); y=np.cos(th)
    V,_ = legendre_orthonormal(y,n); kd=(V*V).sum(0)
    WV=W@V; r=kd*(WV*WV).sum(0)
    return r.max(), y[np.argmax(r)]
for n in [6,10,20,40,80]:
    out=[n]
    for zn, z in [('lob',lobatto(n))]:
        for am in ['design','one','lam/nl2']:
            rm, ym = test(z, am, n)
            out += [zn, am, round(rm,5), round(n*(rm-1),3)]
    print(out, flush=True)
