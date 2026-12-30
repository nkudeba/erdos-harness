import numpy as np
from lag import legendre_orthonormal, lobatto, gauss
def J(x):
    n=len(x); A,_=legendre_orthonormal(x,n); C=np.linalg.inv(A)
    nl=np.sqrt((C*C).sum(1)); lam=1/(A*A).sum(0)
    return (nl*np.sqrt(lam)).sum(), (C*C).sum(), lam.sum()
def numgrad(f,x,h=1e-7):
    g=np.zeros_like(x)
    for i in range(len(x)):
        e=np.zeros_like(x); e[i]=h
        g[i]=(f(np.clip(x+e,-1,1))-f(np.clip(x-e,-1,1)))/(2*h)
    return g
rng=np.random.default_rng(0)
for n in [6,10,16]:
    best=None
    for trial in range(6):
        x = lobatto(n) if trial==0 else np.sort(np.cos(np.pi*np.sort(rng.uniform(0,1,n))))
        f=lambda z: J(np.sort(z))[0]
        step=1e-3
        fx=f(x)
        for it in range(3000):
            g=numgrad(f,x)
            xn=np.clip(x-step*g/ (np.linalg.norm(g)+1e-15),-1,1)
            fn=f(xn)
            if fn<fx: x,fx=xn,fn; step*=1.2
            else: step*=0.5
            if step<1e-12: break
        r=J(np.sort(x))
        if best is None or r[0]<best[0]: best=(r[0],r[1],r[2],np.sort(x))
    print(n,'min J',best[0],'J^2',best[0]**2,'I',best[1],'t',best[2],'I*t',best[1]*best[2])
    print(best[3])
    print('lobatto J^2', J(lobatto(n))[0]**2)
