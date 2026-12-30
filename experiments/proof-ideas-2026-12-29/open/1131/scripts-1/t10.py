import numpy as np
from numpy.polynomial import legendre as L, polynomial as Pm
for n in [6,10,20]:
    c=np.zeros(n); c[-1]=1   # P_{n-1}
    P=L.leg2poly(c); dP=Pm.polyder(P)
    F=Pm.polyadd(Pm.polymul(P,P), Pm.polymul(Pm.polysub([1],[0,0,1]), Pm.polymul(dP,dP))/(n*(n-1)))
    r=Pm.polyroots(F)
    r=r[np.argsort(abs(r))]
    print(n, 'deg', len(F)-1, 'roots:', np.round(r,5))
