"""Referee driver: python3 -I run.py CERT [segments a-b] [--delta-scale x] ; everything that decides is exact."""
import json,sys,subprocess,os,math,time
from fractions import Fraction as F
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lat import *
ONE=1<<60
def fl(x): return (x.numerator*ONE)//x.denominator
def ce(x): return -((-x.numerator*ONE)//x.denominator)
def order(T,I,es):
    """edge order by a line sweep; returns the order with the smallest frontier"""
    best=None
    for ang in range(0,360,7):
        a=math.radians(ang+0.37); key=lambda v:v[0]*math.cos(a)+v[1]*math.sin(a)
        o=sorted(range(len(es)),key=lambda i:(max(key(es[i][0]),key(es[i][1])),min(key(es[i][0]),key(es[i][1]))))
        last={};first={}
        for n,i in enumerate(o):
            for v in es[i][:2]: last[v]=n; first.setdefault(v,n)
        Ts=set(T); cost=0
        for n in range(len(o)):
            w=sum(1 for v in first if first[v]<=n and (v in Ts or last[v]>n)); cost+=4.0**w
        if best is None or cost<best[0]: best=(cost,o)
    return best[1]
def job(T,I,es,w0,w1,delta,m,U):
    """w0,w1,delta per edge (Fractions, Fractions, ints)."""
    E=len(es); o=order(T,I,es); idx={v:i for i,v in enumerate(T+I)}
    full=m>=E-1; nc=E if full else m+1; out=[f"{len(T)} {len(I)} {E} {0 if full else 1} {nc}"]
    for i in o: out.append(f"{idx[es[i][0]]} {idx[es[i][1]]} {delta[i]}")
    for i in o:
        for c in range(nc):
            if full: w=(w0[i],w1[i])[c] if c<2 else F(0)
            else: w=w0[i]+(w1[i]-w0[i])*F(c,m)
            out.append(f"{fl(w)} {ce(w)} {fl(1-w)} {ce(1-w)}")
    if full: M=[[int(i==j) for j in range(nc)] for i in range(nc)]; eta=F(0)
    else:
        n=m+1; A=[[F(math.comb(m,k))*F(j,m)**k*(1-F(j,m))**(m-k) for k in range(n)]+[F(int(i==j)) for i in range(n)] for j in range(n)]
        for c in range(n):
            p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]; q=A[c][c]; A[c]=[x/q for x in A[c]]
            for r in range(n):
                if r!=c and A[r][c]!=0: f=A[r][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
        L=1
        for r in A:
            for x in r[n:]: L=L*x.denominator//math.gcd(L,x.denominator)
        M=[[int(x*L) for x in r[n:]] for r in A]
        xs=[]
        for a,b in zip(w0,w1): mid=(a+b)/2; xs.append(abs(b-a)/2/min(mid,1-mid))
        assert max(xs)<1
        es_=[F(1)]+[F(0)]*(m+1); pr=F(1)
        for x in xs:
            for k in range(m+1,0,-1): es_[k]+=es_[k-1]*x
            pr*=(1+x)/(1-x)
        eta=F(2,m)**(m+1)*F(math.factorial(m),4)*es_[m+1]*pr
    out.append(str(len(M))); out+=[' '.join(map(str,r)) for r in M]
    return '\n'.join(out)+'\n',eta
def endcheck(lat,side,w):
    if lat=='SS': s,d=w; return (s<F(1,2) and d==0) if side=='lower' else s>F(1,2)
    if lat=='EU':
        H,V,S=w; f=[H+V,H+2*S-H*S*S]; return all(x<1 for x in f) if side=='lower' else all(x>1 for x in f)
    if lat=='SU':
        h,t,mm=w; g=lambda q:3*q-q**3-1    # increasing on (0,1), root 2 sin(pi/18)
        if side=='upper': return g(1-h)<0 and g(t)>0
        return g(1-h)>0 and g(t)<0 and mm==0
def main():
    name=sys.argv[1]; C=json.load(open(B+name+'/cert.json')); D,U=C['D'],C['U']; lat=C['lattice']; side=C['side']
    path=[[F(x,D) for x in r] for r in C['path']]; ty=C['types']; cnt=structure(lat,(0,0))[1]
    a,b=(map(int,sys.argv[2].split('-')) if len(sys.argv)>2 else (0,len(path)-2)); scale=F(sys.argv[3]) if len(sys.argv)>3 else F(1)
    hom,sol=(path[0],path[-1]) if side=='lower' else (path[-1],path[0])
    print(name,'homogeneous end',[str(x) for x in hom],'solved end ok:',endcheck(lat,side,sol),'all weights in [0,1]:',all(0<=x<=1 for r in path for x in r),'segments listed',sorted(s['seg'] for s in C['segments'])==list(range(len(path)-1)),flush=True)
    for seg in C['segments']:
        i=seg['seg']
        if not a<=i<=b: continue
        w0=dict(zip(ty,path[i])); w1=dict(zip(ty,path[i+1])); bud={t:F(0) for t in ty}; t0=time.time(); res=[]
        for P in seg['patches']:
            g,es,T,I=patch_check(lat,C['patches'][P['name']]); off,tp=g[0]
            dl=[P['delta'][e[2]] for e in es]; dl=[int(x*scale) for x in dl]
            txt,eta=job(T,I,es,[w0[t] for t in tp],[w1[t] for t in tp],dl,P['m'],U)
            for t,x in zip(tp,dl): bud[t]+=F(x,U)+eta*F(abs(x),U)
            r=subprocess.run([os.path.expanduser('~/refperc/up')],input=txt,capture_output=True,text=True); res.append(r.stdout.strip().replace('\n',' | ')+r.stderr[-200:]+(f' exit {r.returncode}' if r.returncode else ''))
        ok={t:bud[t]<=cnt[t]*(w1[t]-w0[t]) for t in ty}
        print('seg',i,'eta %.2e'%float(eta),'budget',all(ok.values()),{t:'%.2e'%float(cnt[t]*(w1[t]-w0[t])-bud[t]) for t in ty},res,'wall %.0fs'%(time.time()-t0),flush=True)
if __name__=='__main__': main()
