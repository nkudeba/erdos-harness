import numpy as np
from lag import legendre_orthonormal, lobatto
n=160
z=lobatto(n)
A,_ = legendre_orthonormal(z, n); C = np.linalg.inv(A)
G=C@C.T
# Lobatto weights
from numpy.polynomial import legendre as L
c=np.zeros(n); c[-1]=1
Pn1=L.legval(z,c)
w=2/(n*(n-1)*Pn1**2)
print('check w vs int l_k', np.max(abs(w - C[:,0]*np.sqrt(2))))
th1=np.arccos(z[-2])
for frac in [0.25,0.5,0.75]:
    th=frac*th1; y=np.cos(th)
    V,_=legendre_orthonormal(np.array([y]),n); kd=(V*V).sum()
    lk = C@V[:,0]   # l_k(y)
    lam=1/kd
    s_w=(w*lk**2).sum(); full=lk@G@lk
    print('n*theta',n*th,'lam',lam,'sum w l^2',s_w,'int L^2',full,'ratio',s_w/lam, full/lam)
    # tail of w_k l_k(y)^2 contributions
    contrib=w*lk**2
    idx=np.argsort(z)[::-1]
    cs=np.cumsum(contrib[idx])
    print('   cumulative from endpoint (k=1,2,3,5,10,20,40,80,160):',[cs[j-1]/lam for j in [1,2,3,5,10,20,40,80,160]])
