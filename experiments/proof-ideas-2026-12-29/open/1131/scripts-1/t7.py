import numpy as np
from lag import legendre_orthonormal, lobatto
for n in [10,20,40,80,160,320]:
    z=lobatto(n)
    A,_ = legendre_orthonormal(z, n); C = np.linalg.inv(A)
    W = C.T@C; W*=2/np.trace(W)
    th = np.linspace(0,np.pi,60001); y=np.cos(th)
    out=[]
    D=np.empty_like(y)
    for s in range(0,len(y),10000):
        V,_ = legendre_orthonormal(y[s:s+10000],n); kd=(V*V).sum(0)
        WV=W@V; Lam=(WV*WV).sum(0)
        D[s:s+10000]=n*n*(Lam-1/kd)
    i=np.argmax(D)
    print(n,'sup n^2(Lam-lam)',D.max(),'at n*theta',th[i]*n, ' inf', D.min(), flush=True)
