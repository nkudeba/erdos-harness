"""Simulate: level-ordered probing where probes propagate without restriction, but permanent
(top-level) consequences are only recorded for classes with <= W edges.  Goal: all classes with
<= n-2 edges forced 0.  Reports total number of distinct classes ever assigned (cost proxy)."""
import sys, time
from solve import load
n=int(sys.argv[1]); W=int(sys.argv[2]); s=n-2
m, comp, nb = load(n); C=len(m)
val=[-1]*C; trail=[]; ever=set()
def propagate(start, limit):
    i=start
    while i<len(trail):
        K=trail[i]; i+=1
        for g in [K]+list(nb[K].keys()):
            vb=val[g]
            if vb>=0:
                D=sum(w for h,w in nb[g].items() if val[h]>=0 and val[h]!=vb)
                if D>s: return False
                for h,w in nb[g].items():
                    if val[h]<0 and D+w>s and m[h]<=limit:
                        val[h]=vb; trail.append(h); ever.add(h)
            else:
                D0=sum(w for h,w in nb[g].items() if val[h]==1)
                D1=sum(w for h,w in nb[g].items() if val[h]==0)
                if D0>s and D1>s: return False
                if m[g]<=limit and (D0>s or D1>s):
                    val[g]=1 if D0>s else 0; trail.append(g); ever.add(g)
    return True
val[0]=0; trail.append(0); assert propagate(0,W)
BIG=int(sys.argv[3]) if len(sys.argv)>3 else 10**9
order=sorted(range(C),key=lambda g:m[g])
stuck=0; probes=0
for K in order:
    if m[K]>n-2: break
    if val[K]>=0: continue
    probes+=1
    mk=len(trail); val[K]=1; trail.append(K); ever.add(K)
    ok=propagate(mk,BIG)
    while len(trail)>mk: val[trail.pop()]=-1
    if ok: stuck+=1; continue
    val[K]=0; trail.append(K); assert propagate(mk,W)
low=[g for g in range(C) if m[g]<=n-2]
print(f'n={n} W={W}: probes={probes} stuck={stuck}; low classes not zero: {sum(1 for g in low if val[g]!=0)}/{len(low)}; distinct classes ever assigned: {len(ever)} of {C}')
