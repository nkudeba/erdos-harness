"""Brute force test of up.cpp: SS-type small random patches, all 2^E configurations, exact fractions, against 'dump' output; also the order test on up-sets."""
import random,subprocess,os,sys
from fractions import Fraction as F
from itertools import product
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from run import job
def state(T,I,es,mask,skip,op):
    p={v:v for v in T+I}
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for i,(u,v,_) in enumerate(es):
        if (op if i==skip else mask>>i&1): p[f(u)]=f(v)
    r=[f(t) for t in T]; return tuple(min(j for j in range(len(T)) if r[j]==x) for x in r)
random.seed(5); bad=0; tests=0
SHAPES=[([(0,0),(1,0),(2,0),(2,1),(1,1+1),(0,1)],[(1,1)]),([(0,0),(3,0),(3,2),(0,2)],[(1,1),(2,1)])]
for trial in range(12):
    T,I=SHAPES[trial%2]; V=T+I
    es=[(u,v,0) for a,u in enumerate(V) for v in V[a+1:] if u in I or v in I or (V.index(v)-V.index(u)) in(1,) ][:11]
    E=len(es); w0=[F(random.randint(0,99),100) for _ in es]; w1=[F(random.randint(1,99),100) for _ in es]; d=[random.randint(-400000,600000) for _ in es]
    m=E if trial%3 else 5
    txt,eta=job(T,I,es,w0,w1,d,m,1)
    out=subprocess.run([os.path.expanduser('~/refperc/up'),'dump'],input=txt,capture_output=True,text=True).stdout.split('\n')
    got={}
    for l in out[1:]:
        if l.strip():
            k,*c=l.split(); got[tuple(map(int,k.split(',')))]=[tuple(map(int,x.split(':'))) for x in c]
    full=m>=E-1; pts=[F(j,7) for j in range(8)] if full else [F(j,m) for j in range(m+1)]
    from math import comb
    for n,t in enumerate(pts):
        w=[a+(b-a)*t for a,b in zip(w0,w1)]; c={}
        for e in range(E):
            for mask in range(1<<E):
                if mask>>e&1: continue
                pr=F(1)
                for i in range(E):
                    if i!=e: pr*=w[i] if mask>>i&1 else 1-w[i]
                if pr==0: continue
                a=state(T,I,es,mask,e,1); b=state(T,I,es,mask,e,0)
                c[a]=c.get(a,0)+d[e]*pr; c[b]=c.get(b,0)-d[e]*pr
        sc=F(1<<36)   # Q unit: delta*2^(60-24)
        for k,v in c.items():
            g=got[k]
            if full: lo=sum(F(comb(E-1,j))*t**j*(1-t)**(E-1-j)*g[j][0] for j in range(E)); hi=sum(F(comb(E-1,j))*t**j*(1-t)**(E-1-j)*g[j][1] for j in range(E))
            else: lo,hi=g[n]
            tests+=1
            if not lo<=v*sc<=hi or hi-lo>10**5: bad+=1
print('comparisons',tests,'bad',bad)
