import numpy as np
from core import leg, lobatto_nodes
# check normal form ODE for v = sin^{3/2}(th) P'_m(cos th), m=n-1: v'' + ((n-1/2)^2 - 3/(4 sin^2)) v = 0
for n in [5, 12, 40]:
    m=n-1
    th=np.linspace(0.3,2.8,2001); h=th[1]-th[0]
    _,dP=leg(m,np.cos(th)); v=np.sin(th)**1.5*dP
    vpp=(v[2:]-2*v[1:-1]+v[:-2])/h**2
    res=vpp+((n-0.5)**2-3/(4*np.sin(th[1:-1])**2))*v[1:-1]
    print(n,'max |residual|/max|v''|', np.abs(res).max()/np.abs(vpp).max())
    # u = sin^{1/2} P_m : u'' + ((m+1/2)^2 + 1/(4 sin^2)) u = 0
    P,_=leg(m,np.cos(th)); u=np.sqrt(np.sin(th))*P
    upp=(u[2:]-2*u[1:-1]+u[:-2])/h**2
    res2=upp+((m+0.5)**2+1/(4*np.sin(th[1:-1])**2))*u[1:-1]
    print('   u-ODE residual', np.abs(res2).max()/np.abs(upp).max())
    # zeros of P_m: first zero <= pi/nu, gaps <= pi/nu
    from numpy.polynomial import legendre as L
    c=np.zeros(m+1); c[-1]=1; r=np.sort(np.arccos(L.legroots(c)))
    nu=m+0.5
    print('   first zero*nu/pi', r[0]*nu/np.pi, ' max gap*nu/pi', np.diff(r).max()*nu/np.pi)
    z=lobatto_nodes(n); phi=np.sort(np.arccos(np.clip(z,-1,1)))
    print('   Lobatto: endpoint gap', phi[1], ' >= sqrt2/(n-2)', np.sqrt(2)/(n-2), ' interior min gap*(n-1/2)/pi', np.diff(phi[1:-1]).min()*(n-0.5)/np.pi)
