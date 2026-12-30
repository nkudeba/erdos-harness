import numpy as np
from lag import legendre_orthonormal, lobatto, minimize_sym
from numpy.polynomial import legendre as L
rng=np.random.default_rng(1)
def Ival(x):
    n=len(x); A,_=legendre_orthonormal(x,n); C=np.linalg.inv(A); return (C*C).sum(), 1/(A*A).sum(0)
for n in [8,15,30]:
    z=lobatto(n); A,_=legendre_orthonormal(z,n); Cz=np.linalg.inv(A); Iz=(Cz*Cz).sum(); c=2/Iz
    W=c*Cz.T@Cz   # V operator in Legendre coords
    print('n',n,'trace V',np.trace(W))
    worst=-1e9
    configs=[]
    for t in range(200):
        typ=t%4
        if typ==0: x=np.sort(rng.uniform(-1,1,n))
        elif typ==1: x=np.sort(np.cos(np.pi*(np.arange(n)+rng.uniform(-0.45,0.45,n)+0.5)/n))
        elif typ==2: x=np.sort(np.clip(lobatto(n)+rng.normal(0,0.3/n,n),-1,1))
        else: x=np.sort(np.cos(np.pi*np.sort(rng.uniform(0,1,n))))
        if np.min(np.diff(x))<1e-9: continue
        configs.append(x)
    xo,_,_=minimize_sym(n,iters=2000); configs.append(xo); configs.append(lobatto(n)); configs.append(L.leggauss(n)[0])
    for x in configs:
        I,lam=Ival(x)
        V,_=legendre_orthonormal(x,n)
        WV=W@V; Lam=(WV*WV).sum(0)
        b1=lam.sum(); b2=4/Lam.sum()
        assert b1<=I*(1+1e-9) and b2<=I*(1+1e-9), (I,b1,b2)
        worst=max(worst, n*(2-max(b1,b2)))
    print('  all bounds valid; worst n*(2-max(t,4/sumLam)) over tested =', worst, ' (max over configs of n*(2-bound))')
