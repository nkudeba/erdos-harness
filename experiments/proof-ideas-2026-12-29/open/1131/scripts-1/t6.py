import numpy as np
from lag import legendre_orthonormal, lobatto
for n in [20,40,80,160]:
    z=lobatto(n)
    A,_ = legendre_orthonormal(z, n); C = np.linalg.inv(A)
    W = C.T@C; W*=2/np.trace(W)
    th = np.linspace(0,np.pi,40001); y=np.cos(th)
    V,_ = legendre_orthonormal(y,n); kd=(V*V).sum(0)
    WV=W@V; r=kd*(WV*WV).sum(0)
    i=np.argmax(r)
    # profile near endpoint in units of n*theta
    sel=[np.argmin(abs(th*n-s)) for s in [0,0.5,1,2,3,5,10,20,40,n*np.pi/2]]
    print(n, 'max', r.max(), 'at n*theta', th[i]*n, 'cond', np.linalg.cond(A))
    print('   profile n(r-1):', [round(n*(r[j]-1),3) for j in sel])
