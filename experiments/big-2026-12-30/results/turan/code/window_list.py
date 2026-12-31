"""Like window_sim.py, but prints every probe (class, refuted?, trail size, max level)."""
import sys, time
import numpy as np
from solve import load
from canon import decode
n=int(sys.argv[1]); W=int(sys.argv[2]); BIG=int(sys.argv[3]) if len(sys.argv)>3 else 10**9; s=n-2
m, comp, nb = load(n); C=len(m)
codes=[int(c) for c in np.load(f'data_n{n}.npz')['codes']]
def desc(g):
    adj=decode(n,codes[g]); E=[(i,j) for i in range(n) for j in range(i+1,n) if adj[i]>>j&1]
    return f"m={m[g]} E={E}"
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
t0=time.time()
val[0]=0; trail.append(0); assert propagate(0,W)
print('after f(empty)=0: zeros', len(trail))
order=sorted(range(C),key=lambda g:m[g])
for K in order:
    if m[K]>n-2: break
    if val[K]>=0: continue
    mk=len(trail); val[K]=1; trail.append(K); ever.add(K)
    ok=propagate(mk,BIG)
    tl=len(trail)-mk; ml=max(m[g] for g in trail[mk:])
    while len(trail)>mk: val[trail.pop()]=-1
    print(('STUCK  ' if ok else 'refuted ')+desc(K), f'trail={tl} maxlev={ml}', flush=True)
    if ok: continue
    val[K]=0; trail.append(K); assert propagate(mk,W)
    print(f'    permanent zeros now {len(trail)}  t={time.time()-t0:.0f}s', flush=True)
low=[g for g in range(C) if m[g]<=n-2]
print(f'low classes not zero: {sum(1 for g in low if val[g]!=0)}/{len(low)}; ever {len(ever)}')
