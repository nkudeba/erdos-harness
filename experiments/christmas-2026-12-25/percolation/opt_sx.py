"""Search the C2-symmetric critical isoradial weights on SH + chords for the endpoint that gives the best small-patch bound."""
import sys, subprocess, random, math
sys.path.insert(0,'.')
import numpy as np
from isoradial_lp import *
LATN='SC'
import regions as R
def cl(v): return (v[0]+3*v[1])%7
el=[]; seen=set()
for a in range(-7,8):
    for b in range(-7,8):
        for p,q,t in R.LAT[LATN]['f'](a,b):
            k=(cl(p),q[0]-p[0],q[1]-p[1])
            if k in seen: continue
            seen.add(k); el.append((p,q,t))
ed,fa,nv=periodic(el,cl,R.LAT[LATN]['pos']); T=R.LAT[LATN]['types']; m=len(T); tix=[T.index(t) for _,_,t in el]
rows=[];rhs=[]
for v in range(nv):
    r=np.zeros(m);d=0
    for i,(a,b) in enumerate(ed):
        c=(a==v)+(b==v); r[tix[i]]+=c; d+=c
    rows.append(r);rhs.append(60*d-120)
for f in fa:
    r=np.zeros(m)
    for i in f: r[tix[i]]+=1
    rows.append(r);rhs.append(120)
A=np.array(rows);b=np.array(rhs,float)
u0=np.array([u_of(.43431) if t[0]!='A' else 60. for t in T]); n=np.array(R.LAT[LATN]['n'],float)
U,S,Vt=np.linalg.svd(A); rk=int((S>1e-9).sum()); N=Vt[rk:].T
part=np.linalg.lstsq(A,b,rcond=None)[0]
print('edges',len(el),'faces',len(fa),'V',nv,'types',m,'rank',rk,'free',N.shape[1],'resid',abs(A@part-b).max())
def proj(target,wt):
    W=np.diag(wt); z=np.linalg.solve(N.T@W@N,N.T@W@(target-part)); return part+N@z
def lpsol():
    r=lp(np.concatenate([n,n]),np.hstack([A,-A]),b-A@u0,np.concatenate([60-u0,u0])); print('LP cost',r[0]); return u0+r[1][:m]-r[1][m:]
def ev(u,reg,Ns=3,modes=('lower','upper')):
    if u.min()<0.01 or u.max()>60: return None
    w=[('%.8f'%max(0,p_of(x))) for x in u]
    ps=[subprocess.Popen(['wsl','--','bash','-c','cd ~/percA; ./subst2 %s %s %d %s 2>/dev/null'%(reg,md,Ns,' '.join(w))],stdout=subprocess.PIPE,text=True) for md in modes]
    out=[]
    for p in ps:
        o=p.communicate()[0]
        out.append(float(o.split('p=')[1]) if 'p=' in o else None)
    return out
if __name__=='__main__':
    reg=sys.argv[1]; it=int(sys.argv[2]); mode=sys.argv[3]; random.seed(5); np.random.seed(int(sys.argv[4]) if len(sys.argv)>4 else 1)
    best=None; cand=[proj(u0,n),proj(u0,n*0+1),lpsol()]
    try: cand.insert(0,np.array([float(x) for x in open('opt_%s.txt'%mode).read().split()]))
    except Exception: pass
    sg=1 if mode=='lower' else -1
    for u in cand:
        r=ev(u,reg,modes=(mode,)); print(r,np.round(u,2))
        if r and r[0] and (best is None or sg*(r[0]-best[0])>0): best=(r[0],u)
    step=2.5
    for i in range(it):
        z=N@np.random.randn(N.shape[1]); u=best[1]+step*z*random.random(); u=np.where((u>60)&(u<60+1e-9),60,u)
        if u.max()>60:  # slide along the boundary u_A<=60
            continue
        r=ev(u,reg,modes=(mode,))
        if r and r[0] and sg*(r[0]-best[0])>1e-7: best=(r[0],u); print(i,'%.6f'%best[0],np.round(u,2),flush=True); step*=1.3
        else: step=max(step*0.93,0.1)
    print('BEST',mode,best[0],' '.join('%s=%.4f'%(t,p_of(x)) for t,x in zip(T,best[1])))
    open('opt_%s.txt'%mode,'w').write(' '.join('%.10f'%x for x in best[1]))
