"""Attack on Lemma 2 (pure Python). Inhomogeneous triangular lattice, critical surface kappa=a+b+c-abc=1 known exactly.
Minimise grad kappa . v, v_t=sum_{e of type t} delta_e / n_t, over |delta_e|<=1 with sum delta_e D_e upward. A negative minimum refutes the lemma."""
import math,random,sys,time
from itertools import combinations
def law(T,V,es,w):
    E=len(es); ix={v:i for i,v in enumerate(V)}; st={tuple(range(len(V))):(1.0,[0.0]*E)}
    for n,(u,v,_) in enumerate(es):
        a,b=ix[u],ix[v]; ns={}; W=w[n]
        def add(k,p,q,s,f):
            r=ns.get(k)
            if r is None: r=ns[k]=[0.0,[0.0]*E]
            r[0]+=p*f
            for i in range(n): r[1][i]+=q[i]*f
            r[1][n]+=s*p
        for k,(p,q) in st.items():
            add(k,p,q,-1,1-W); x,y=min(k[a],k[b]),max(k[a],k[b]); add(tuple(x if z==y else z for z in k) if x!=y else k,p,q,1,W)
        st=ns
    out={}
    for k,(p,q) in st.items():
        t=k[:len(T)]; r=tuple(t.index(x) for x in t); o=out.setdefault(r,[0.0]*E)
        for i in range(E): o[i]+=q[i]
    return out
def nonx(k): return not any(k[a]==k[c]!=k[b]==k[d] for a,b,c,d in combinations(range(len(k)),4))
def order(ks):
    ks=set(ks); q=list(ks); up={}; i=0
    while i<len(q):
        k=q[i]; i+=1; up[k]=[]
        for x,y in combinations(sorted(set(k)),2):
            m=tuple(x if z==y else z for z in k)
            if nonx(m):
                if m not in ks: ks.add(m); q.append(m)
                up[k].append(m)
    ix={k:i for i,k in enumerate(q)}; return q,[[ix[m] for m in up[k]] for k in q]
def minup(c,up,dn):
    """minimum over up-sets of c(A): max-flow of the negative mass upward, then the unreachable side"""
    N=len(c); e=c[:]; f={}
    while True:
        lev=[-1]*N; q=[i for i in range(N) if e[i]>1e-13]
        for i in q: lev[i]=0
        for x in q:
            for y in dn[x]:
                if lev[y]<0: lev[y]=lev[x]+1; q.append(y)
            for y in up[x]:
                if lev[y]<0 and f.get((x,y),0)>1e-13: lev[y]=lev[x]+1; q.append(y)
        S=[i for i in range(N) if e[i]<-1e-13 and lev[i]>0]
        if not S:
            A=[i for i in range(N) if lev[i]<0]; return sum(c[i] for i in A),A
        for s in S:
            while e[s]<-1e-13:
                path=[s]; ok=False
                while path:
                    x=path[-1]
                    if e[x]>1e-13: ok=True; break
                    nx=-1
                    for y in up[x]:
                        if lev[y]==lev[x]-1: nx=y; break
                    if nx<0:
                        for y in dn[x]:
                            if lev[y]==lev[x]-1 and f.get((y,x),0)>1e-13: nx=y; break
                    if nx<0: lev[x]=-5; path.pop()
                    else: path.append(nx)
                if not ok: break
                am=min(-e[s],e[path[-1]]); hop=list(zip(path,path[1:])); isup=[y in upS[x] for x,y in hop]
                for (x,y),u in zip(hop,isup):
                    if not u: am=min(am,f[(y,x)])
                for (x,y),u in zip(hop,isup):
                    if u: f[(x,y)]=f.get((x,y),0)+am
                    else: f[(y,x)]-=am
                e[s]+=am; e[path[-1]]-=am
def simplex(g,cuts,E):
    n=2*E; R=[[-a for a in r]+list(r)+[0.0] for r in cuts]+[[float(i==j) for j in range(n)]+[1.0] for i in range(n)]
    m=len(R); T=[r[:n]+[float(i==j) for j in range(m)]+[r[n]] for i,r in enumerate(R)]; z=[x for x in g]+[-x for x in g]+[0.0]*m+[0.0]; B=list(range(n,n+m))
    for i in range(len(cuts)): T[i][-1]=1e-11*(i+1)     # tiny perturbation against cycling
    for it in range(20000):
        j=min(range(n+m),key=lambda j:z[j]) if it<5000 else next((j for j in range(n+m) if z[j]<-1e-10),0)
        if z[j]>=-1e-10: break
        r=min((i for i in range(m) if T[i][j]>1e-9),key=lambda i:(T[i][-1]/T[i][j],B[i]),default=None)
        if r is None: raise SystemExit('unbounded')
        p=T[r][j]; T[r]=[x/p for x in T[r]]; pr=T[r]
        for i in range(m):
            if i!=r and T[i][j]: h=T[i][j]; T[i]=[x-h*y for x,y in zip(T[i],pr)]
        h=z[j]; z=[x-h*y for x,y in zip(z,pr)]; B[r]=j
    x=[0.0]*(n+m)
    for i,b in enumerate(B): x[b]=T[i][-1]
    return [x[i]-x[E+i] for i in range(E)]
def tri(I):
    N={'a':(1,0),'b':(0,1),'c':(1,-1)}; es=[]; V=set(I)
    for x in I:
        for p,q in N.values(): V|={(x[0]+p,x[1]+q),(x[0]-p,x[1]-q)}
    for x in sorted(V):
        for t,(p,q) in N.items():
            if (x[0]+p,x[1]+q) in V: es.append((x,(x[0]+p,x[1]+q),t))
    cx=sum(v[0]+.5*v[1] for v in V)/len(V); cy=sum(v[1] for v in V)/len(V)*3**.5/2
    return sorted(V-set(I),key=lambda v:math.atan2(v[1]*3**.5/2-cy-1e-4,v[0]+.5*v[1]-cx)),list(I),es
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 3)
for I in ([(0,0)],[(0,0),(1,0)]):
    T,I,es=tri(I); E=len(es)
    for trial in range(1):
        q=2*math.sin(math.pi/18); a,b=(q,q) if trial==0 else (random.uniform(.1,.6),random.uniform(.1,.35)); c=(1-a-b)/(1-a*b)
        w=dict(a=a,b=b,c=c); g=dict(a=1-b*c,b=1-a*c,c=1-a*b); L=law(T,T+I,es,[w[t] for *_,t in es]); ks,up=order(L); upS=[set(x) for x in up]; dn=[[] for _ in ks]
        for i,u in enumerate(up):
            for y in u: dn[y].append(i)
        Dm=[L.get(k,[0.0]*E) for k in ks]
        for wrong in map(float,sys.argv[2].split(",")):
            n=dict(a=1,b=1,c=wrong); obj=[g[t]/n[t] for *_,t in es]; cuts=[]; t0=time.time()
            for it in range(400):
                d=simplex(obj,cuts,E); m=sum(x*y for x,y in zip(obj,d)); cm=[sum(x*y for x,y in zip(r,d)) for r in Dm]; val,A=minup(cm,up,dn)
                if val>-1e-9 or time.time()-t0>150: break
                r=[sum(Dm[i][e] for i in A) for e in range(E)]; s=max(map(abs,r)); cuts.append([x/s for x in r])
            print(len(T),len(I),E,len(ks),'w=(%.3f,%.3f,%.3f) n_c=%.1f'%(a,b,c,wrong),'min grad.v=%.3e'%m,'max|delta|=%.2f'%max(map(abs,d)),'cuts',len(cuts),'violation %.1e'%val,flush=True)
