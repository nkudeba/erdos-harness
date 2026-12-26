"""Attack on Lemma 2: on the inhomogeneous triangular lattice the critical surface is kappa=a+b+c-abc=1 (exactly known).
At critical points no admissible direction may point into the subcritical side: minimise grad kappa . v over all delta with sum delta_e D_e upward."""
import sys,random,numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,hstack,csr_matrix
from itertools import combinations
def law(T,V,es,w):
    """dict partition-of-T -> prob, and derivative list, by a dual-number sweep (float)"""
    E=len(es); st={tuple(range(len(V))):(1.0,np.zeros(E))}
    ix={v:i for i,v in enumerate(V)}
    for n,(u,v,_) in enumerate(es):
        a,b=ix[u],ix[v]; ns={}
        def add(k,p,q):
            if k in ns: ns[k][0]+=p; ns[k][1]+=q
            else: ns[k]=[p,q.copy()]
        for k,(p,q) in st.items():
            q1=q*(1-w[n]); q1[n]-=p; add(k,p*(1-w[n]),q1)
            x,y=sorted((k[a],k[b])); m=tuple(x if z==y else z for z in k); q2=q*w[n]; q2[n]+=p; add(m,p*w[n],q2)
        st={k:tuple(v) for k,v in ns.items()}
    out={}
    for k,(p,q) in st.items():
        t=k[:len(T)]; r=tuple(t.index(x) for x in t)
        if r in out: out[r]=out[r]+q
        else: out[r]=q.copy()
    return out
def covers(ks):
    ks=set(ks); q=list(ks); arcs=[]
    def nonx(k):
        n=len(k)
        return not any(k[a]==k[c]!=k[b]==k[d] for a,b,c,d in combinations(range(n),4))
    i=0
    while i<len(q):
        k=q[i]; i+=1
        for x,y in combinations(sorted(set(k)),2):
            m=tuple(x if z==y else z for z in k)
            if nonx(m):
                if m not in ks: ks.add(m); q.append(m)
                arcs.append((k,m))
    return q,arcs
def attack(T,I,es,wt,grad,n):
    V=T+I; w=[wt[t] for *_,t in es]; L=law(T,V,es,w); ks,arcs=covers(L); ix={k:i for i,k in enumerate(ks)}; E=len(es)
    D=np.zeros((len(ks),E)); 
    for k,q in L.items(): D[ix[k]]=q
    r=[];c=[];d=[]
    for j,(a,b) in enumerate(arcs): r+=[ix[a],ix[b]]; c+=[j,j]; d+=[-1.0,1.0]
    Aeq=hstack([csr_matrix(D),-coo_matrix((d,(r,c)),shape=(len(ks),len(arcs)))]).tocsr()
    obj=np.concatenate([[grad[t]/n[t] for *_,t in es],np.zeros(len(arcs))])
    R=linprog(obj,A_eq=Aeq,b_eq=np.zeros(len(ks)),bounds=[(-1,1)]*E+[(0,None)]*len(arcs),method='highs')
    return R.status,R.fun,(np.abs(R.x[:E]).sum() if R.x is not None else None),len(ks)
def tri(I):
    N={'a':(1,0),'b':(0,1),'c':(1,-1)}; es=[];V=set(I)
    for x in I:
        for t,(p,q) in N.items(): V|={(x[0]+p,x[1]+q),(x[0]-p,x[1]-q)}
    for x in sorted(V):
        for t,(p,q) in N.items():
            y=(x[0]+p,x[1]+q)
            if y in V: es.append((x,y,t))
    cx=sum(v[0]+.5*v[1] for v in V)/len(V)+1e-3; cy=sum(v[1] for v in V)/len(V)+1e-3
    T=sorted(V-set(I),key=lambda v:np.arctan2((v[1]-cy)*3**.5/2,v[0]+.5*v[1]-cx)); return T,list(I),es
random.seed(3)
for I in ([(0,0)],[(0,0),(1,0)],[(0,0),(1,0),(0,1)]):
    T,I,es=tri(I)
    for trial in range(4 if len(I)<3 else 2):
        q=2*np.sin(np.pi/18); a,b=(q,q) if trial==0 else (random.uniform(.1,.6),random.uniform(.1,.35)); c=(1-a-b)/(1-a*b); w=dict(a=a,b=b,c=c)
        g=dict(a=1-b*c,b=1-a*c,c=1-a*b)
        s,f,m,k=attack(T,I,es,w,g,dict(a=1,b=1,c=1)); s2,f2,_,_=attack(T,I,es,w,g,dict(a=1,b=1,c=1.1))
        print(len(T),len(I),len(es),k,'weights %.3f %.3f %.3f'%(a,b,c),'min grad.v = %.3e'%f,'|delta|=%.2f'%m,'| wrong count n_c=1.1: %.3e'%f2,flush=True)
