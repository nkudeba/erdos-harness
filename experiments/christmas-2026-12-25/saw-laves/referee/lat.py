# Referee's lattices: grow the Archimedean tiling from its vertex type with exact coordinates in Z[zeta24],
# find its periods, take the dual on the torus, verify it in integers, compute flag orbits, compare with a table.
import sys, math, os
sys.setrecursionlimit(100000)
Z=[]
for k in range(24):
    v=[0]*8; kk=k%12; s=1 if k<12 else -1
    if kk<8: v[kk]=s
    else: v[kk-4]+=s; v[kk-8]-=s      # z^8=z^4-1
    Z.append(tuple(v))
add=lambda a,b: tuple(x+y for x,y in zip(a,b))
sub=lambda a,b: tuple(x-y for x,y in zip(a,b))
C=[(math.cos(math.pi*k/12),math.sin(math.pi*k/12)) for k in range(8)]
def xy(p): return (sum(a*c[0] for a,c in zip(p,C)), sum(a*c[1] for a,c in zip(p,C)))
ANG={3:4,4:6,6:8,8:9,12:10}
def polyg(p,d,n):
    out=[]; q=p; e=24//n
    for k in range(n):
        out.append((q,(d+k*e)%24)); q=add(q,Z[(d+k*e)%24])
    assert q==p
    return out
def grow(typ,R):
    n=len(typ)
    seqs=set()
    for s in (typ,typ[::-1]):
        for r in range(n): seqs.add(tuple(s[r:]+s[:r]))
    V={}         # vertex -> {start dir: n}
    polys={}     # frozenset(vertices)-> ordered tuple
    def options(p):
        S=V[p]; a=min(S); res=set()
        for sq in seqs:
            if sq[0]!=S[a]: continue
            d=a; m={}
            for x in sq: m[d%24]=x; d+=ANG[x]
            if all(m.get(k)==x for k,x in S.items()): res.add(tuple(sorted((k,x) for k,x in m.items() if k not in S)))
        return res
    def place(p,d,k,trail):
        P=polyg(p,d,k); key=frozenset(q for q,_ in P)
        if key in polys: return False
        for q,s in P:
            S=V.setdefault(q,{})
            for k2,x in S.items():
                if (s-k2)%24<ANG[x] or (k2-s)%24<ANG[k]: return False
            S[s]=k; trail.append((q,s))
        polys[key]=tuple(q for q,_ in P); trail.append((None,key))
        return True
    def undo(trail):
        for q,s in reversed(trail):
            if q is None: del polys[s]
            else: del V[q][s]
    O=(0,)*8; V[O]={}
    d=0
    for x in typ: assert place(O,d,x,[]); d+=ANG[x]
    full=lambda p: sum(ANG[x] for x in V[p].values())==24
    nodes=[0]
    def solve():
        nodes[0]+=1
        best=None
        for p in list(V):
            if not V[p] or full(p): continue
            x,y=xy(p); r=math.hypot(x,y)
            o=options(p)
            if not o: return False
            if r>R: continue
            k=(len(o)>1, r, p)
            if best is None or k<best[0]: best=(k,p,o)
        if best is None: return True
        _,p,o=best
        for ch in sorted(o):
            tr=[]
            if all(place(p,d,x,tr) for d,x in ch) and solve(): return True
            undo(tr)
        return False
    assert solve(), 'no tiling'
    return V,polys,nodes[0]
def build(typ,R=9.0):
    V,polys,nd=grow(typ,R)
    cen={k:tuple(sum(c)/len(P) for c in zip(*map(xy,P))) for k,P in polys.items()}
    R0=3.2
    near=[P for k,P in polys.items() if math.hypot(*cen[k])<R0]
    per=[]
    for p in V:
        x,y=xy(p); r=math.hypot(x,y)
        if 0.1<r<R-R0-0.7 and all(frozenset(add(q,p) for q in P) in polys for P in near): per.append((r,p))
    per.sort()
    t1=per[0][1]; a=xy(t1); cand=[]
    for r,p in per:
        b=xy(p); cr=a[0]*b[1]-a[1]*b[0]
        if cr>1e-6: t2=p; break
    b=xy(t2); det=a[0]*b[1]-a[1]*b[0]
    def cell(c):
        u=(c[0]*b[1]-c[1]*b[0])/det+0.01234; v=(a[0]*c[1]-a[1]*c[0])/det+0.00717
        fu,fv=math.floor(u),math.floor(v)
        assert min(u-fu,fu+1-u,v-fv,fv+1-v)>1e-6
        return fu,fv
    comb=lambda m,t,s,w: tuple(m*x+s*y for x,y in zip(t,w))
    def cls(key):
        P=polys[key]; u,v=cell(cen[key]); sh=comb(u,t1,v,t2)
        return frozenset(sub(q,sh) for q in P),u,v
    # classes met near the origin
    edge={}
    for k,P in polys.items():
        for i in range(len(P)): edge[(P[i],P[(i+1)%len(P)])]=k
    idx={}; base=[]
    for k in sorted(polys,key=lambda k:(math.hypot(*cen[k]),cen[k])):
        if math.hypot(*cen[k])<R0+2.2:
            c,u,v=cls(k)
            if c not in idx: idx[c]=len(base); base.append((k,u,v))
    nb=[]
    for k,u,v in base:
        P=polys[k]; L=[]
        for i in range(len(P)):
            kk=edge[(P[(i+1)%len(P)],P[i])]; c,u2,v2=cls(kk); L.append((idx[c],u2-u,v2-v))
        nb.append(L)
    pos=[(cen[k][0]-u*a[0]-v*b[0],cen[k][1]-u*a[1]-v*b[1]) for k,u,v in base]
    return nb,pos,a,b,nd
def revs(nb):
    out=[]
    for c,L in enumerate(nb):
        r=[]
        for (d,x,y) in L:
            j=[i for i,e in enumerate(nb[d]) if e==(c,-x,-y)]
            assert len(j)==1; r.append(j[0])
        out.append(r)
    return out
def verify(nb,typ):
    """integers only: connected map on the torus, every face (vertex of the tiling) closes up with cyclic degree sequence typ"""
    rv=revs(nb); n=len(nb); D=[(c,i) for c in range(n) for i in range(len(nb[c]))]
    seqs=set()
    for s in (typ,typ[::-1]):
        for r in range(len(typ)): seqs.add(tuple(s[r:]+s[:r]))
    seen=set(); F=0
    for d in D:
        if d in seen: continue
        F+=1; c,i=d; X=Y=0; ds=[]
        while (c,i) not in seen:
            seen.add((c,i)); ds.append(len(nb[c])); e,x,y=nb[c][i]; X+=x; Y+=y; j=rv[c][i]; c,i=e,(j-1)%len(nb[e])
        assert (c,i)==d and X==0 and Y==0 and tuple(ds) in seqs, ('face',ds,X,Y)
    assert n-len(D)//2+F==0
    # connected and the cell offsets of closed walks generate Z^2: BFS on the cover
    S={(0,0,0)}; Q=[(0,0,0)]
    for c,x,y in Q:
        for d,u,v in nb[c]:
            t=(d,x+u,y+v)
            if t not in S and abs(t[1])<=6 and abs(t[2])<=6: S.add(t); Q.append(t)
    assert all((c,x,y) in S for c in range(n) for x in range(-2,3) for y in range(-2,3))
    return n,len(D)//2,F
def flags(nb):
    rv=revs(nb); lab={(c,i,e):len(nb[c]) for c in range(len(nb)) for i in range(len(nb[c])) for e in (1,-1)}
    while True:
        sig={f:(lab[f],lab[(f[0],(f[1]+f[2])%len(nb[f[0]]),f[2])],lab[(nb[f[0]][f[1]][0],rv[f[0]][f[1]],f[2])]) for f in lab}
        ids={s:i for i,s in enumerate(sorted(set(sig.values())))}
        new={f:ids[sig[f]] for f in lab}
        if len(ids)==len(set(lab.values())): return new
        lab=new
def iso(T,G):
    """all isomorphisms of periodic maps T -> G : class map, dart shift, sign, linear part. T cyclic order may be either way"""
    rT,rG=revs(T),revs(G); out=[]
    if len(T)!=len(G): return out
    for sg in (1,-1):
        for k in range(len(G)):
            if len(G[k])!=len(T[0]): continue
            for j in range(len(G[k])):
                M={0:(k,j,0,0,0,0)}   # c -> class, shift r, my offset, table offset of the tree copy
                Q=[0]; ok=True; eq=[]
                for c in Q:
                    g,r,ox,oy,tx,ty=M[c]
                    for i,(d,x,y) in enumerate(T[c]):
                        m=(r+sg*i)%len(G[g]); h,u,v=G[g][m]
                        if len(G[h])!=len(T[d]): ok=False; break
                        r2=(rG[g][m]-sg*rT[c][i])%len(G[h])
                        im=(h,r2,ox+u,oy+v,tx+x,ty+y)
                        if d not in M: M[d]=im; Q.append(d)
                        else:
                            q=M[d]
                            if q[:2]!=im[:2]: ok=False; break
                            eq.append((im[4]-q[4],im[5]-q[5],im[2]-q[2],im[3]-q[3]))
                    if not ok: break
                if not ok or len({q[0] for q in M.values()})!=len(G): continue
                # linear map L with L(t)=g for all equations
                nz=[e for e in eq if (e[0],e[1])!=(0,0)]; sol=None
                for a in nz:
                    for b in nz:
                        dt=a[0]*b[1]-a[1]*b[0]
                        if abs(dt)==1 and sol is None:
                            # columns: L*(a0,a1)=(a2,a3), L*(b0,b1)=(b2,b3)
                            sol=((a[2]*b[1]-b[2]*a[1])*dt,(-a[2]*b[0]+b[2]*a[0])*dt,(a[3]*b[1]-b[3]*a[1])*dt,(-a[3]*b[0]+b[3]*a[0])*dt)
                if sol is None: continue
                l=sol
                if abs(l[0]*l[3]-l[1]*l[2])!=1: continue
                if all((l[0]*e[0]+l[1]*e[1],l[2]*e[0]+l[3]*e[1])==(e[2],e[3]) for e in eq): out.append((sg,M,l))
    return out
def table(fn):
    t=list(map(int,open(fn).read().split())); k=1; nb=[]
    for _ in range(t[0]):
        d=t[k]; nb.append([tuple(t[k+1+3*i:k+4+3*i]) for i in range(d)]); k+=1+3*d
    return nb
NAMES={'D33434':[3,3,4,3,4],'D33344':[3,3,3,4,4],'D33336':[3,3,3,3,6],'D3464':[3,4,6,4],'Dkagome':[3,6,3,6],'D488':[4,8,8],'D4612':[4,6,12],
 'D31212':[3,12,12],'square':[4,4,4,4],'honeycomb':[3]*6}
if __name__=='__main__':
    tabdir,outdir=sys.argv[1:3]; os.makedirs(outdir,exist_ok=True)
    G={}
    for name,typ in NAMES.items():
        nb,pos,a,b,nd=build(typ); info=verify(nb,typ); rv=revs(nb); fl=flags(nb); G[name]=nb
        T=table(f'{tabdir}/{name}.txt'); I=iso(T,nb); auto=iso(nb,nb)
        vo=[min(fl[(c,i,e)] for i in range(len(nb[c])) for e in (1,-1)) for c in range(len(nb))]
        nfo=len(set(fl.values())); nfl=len(fl)
        print(f'{name:10s} type {typ} search nodes {nd}: V,E,F per cell {info}, degrees {[len(x) for x in nb]}, vertex orbits {len(set(vo))}, flags {nfl} in {nfo} orbits, automorphisms mod my translations {len(auto)}, isomorphisms from the table {len(I)}')
        assert I, name
        assert nfl==nfo*len(auto) 
        with open(f'{outdir}/{name}.lat','w') as f:
            print(len(nb),file=f)
            for c in range(len(nb)):
                print(len(nb[c]),*pos[c],file=f)
                for i,(d,x,y) in enumerate(nb[c]): print(d,x,y,rv[c][i],fl[(c,i,1)],fl[(c,i,-1)],file=f)
            print(*a,*b,file=f)
            sg,M,l=I[0]
            print(sg,file=f)
            for c in range(len(T)): print(M[c][0],M[c][1],vo[M[c][0]],file=f)
    print('cross isomorphisms between different lattices:',[(x,y) for x in G for y in G if x<y and iso(G[x],G[y])])
