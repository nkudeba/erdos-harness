"""Own lattice definitions and structural checks (referee). Exact integers/fractions only."""
import json,sys,math
from fractions import Fraction as F
from itertools import product
B='/mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/percA_cert/'
TRI=[(1,0),(0,1),(1,-1)]
def lattice(name,off=(0,0)):
    """returns (period basis, is_vertex, list of edges as function of base vertex)"""
    ox,oy=off
    if name=='SS':
        per=((2,0),(0,2))
        def out(x,y):
            r=[((x+1,y),'s'),((x,y+1),'s')]
            a,b=x-ox,y-oy
            if (a+b)%2==0 and a%2==0: r.append(((x+1,y+1),'d'))
            if (a+b)%2==1 and a%2==1: r.append(((x+1,y-1),'d'))  # anti-diagonal of the square with lower-left (a,b-1), a odd, b-1 odd
            return r
        vert=lambda x,y:True
    elif name=='EU':
        per=((1,0),(0,2))
        def out(x,y):
            if (y-oy)%2==0: return [((x+1,y),'H'),((x,y+1),'S'),((x+1,y+1),'S')]
            return [((x+1,y),'H'),((x,y+1),'V')]
        vert=lambda x,y:True
    elif name=='SU':
        per=((7,0),(4,1))
        hub=lambda x,y:((x-ox)-4*(y-oy))%7==0
        vert=lambda x,y:not hub(x,y)
        nb=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
        def typ(u,v):
            d=(v[0]-u[0],v[1]-u[1]); i=nb.index(d)
            c1=(u[0]+nb[(i+1)%6][0],u[1]+nb[(i+1)%6][1]); c2=(u[0]+nb[(i-1)%6][0],u[1]+nb[(i-1)%6][1])
            if hub(*c1) or hub(*c2): return 'h'          # edge of a hexagon
            def free(a,b,c):   # triangle abc with no hexagon edge: none of its three edges has a hub opposite
                T=[a,b,c]
                for p in range(3):
                    x1,x2,o=T[p],T[(p+1)%3],T[(p+2)%3]
                    r=(x1[0]+x2[0]-o[0],x1[1]+x2[1]-o[1])
                    if hub(*r): return False
                return True
            f=[free(u,v,c1),free(u,v,c2)]
            return 'm' if not any(f) else 't'
        def out(x,y):
            if not vert(x,y): return []
            return [((x+a,y+b),typ((x,y),(x+a,y+b))) for a,b in TRI if vert(x+a,y+b)]
    return per,vert,out
def edges_box(name,off,R):
    per,vert,out=lattice(name,off); E={}
    for x in range(-R,R+1):
        for y in range(-R,R+1):
            for v,t in out(x,y): E[frozenset([(x,y),v])]=t
    return E
def reps(per):
    (a,b),(c,d)=per; det=abs(a*d-b*c); seen={}; 
    for x in range(-8,9):
        for y in range(-8,9):
            k=red((x,y),per)
            if k not in seen: seen[k]=(x,y)
    assert len(seen)==det; return list(seen)
def red(p,per):
    (a,b),(c,d)=per; det=a*d-b*c
    s=F(p[0]*d-p[1]*c,det); t=F(a*p[1]-b*p[0],det); s=math.floor(s); t=math.floor(t)
    return (p[0]-s*a-t*c,p[1]-s*b-t*d)
def structure(name,off):
    per,vert,out=lattice(name,off); E=edges_box(name,off,14); nbr={}
    for e in E:
        u,v=tuple(e); nbr.setdefault(u,[]).append(v); nbr.setdefault(v,[]).append(u)
    skew=name=='SU'
    def ang(d): 
        x,y=(d[0]+0.5*d[1],d[1]*math.sqrt(3)/2) if skew else d
        return math.atan2(y,x)
    rot={u:sorted(n,key=lambda v:ang((v[0]-u[0],v[1]-u[1]))) for u,n in nbr.items()}
    def face(u,v):
        n=0;a,b=u,v
        while True:
            r=rot[b]; w=r[(r.index(a)-1)%len(r)]; a,b=b,w; n+=1
            if (a,b)==(u,v): return n
            assert n<20
    cfg=set()
    for r in reps(per):
        if not vert(*r): continue
        seq=[face(r,v) for v in rot[r]]
        cfg.add(max(tuple(seq[i:]+seq[:i]) for i in range(len(seq))))
        if len(seq)!=5: raise SystemExit('degree')
    # counts
    cnt={}; cls=set()
    for r in reps(per):
        for v,t in out(*r): cnt[t]=cnt.get(t,0)+1
    # orbits of type-preserving affine maps x->Ax+b normalising the period lattice
    inner=[e for e in E if all(max(abs(c) for c in p)<=4 for p in e)]
    def ecl(e):
        u,v=sorted(e); c=[]
        for p,q in((u,v),(v,u)):
            k=red(p,per); c.append((k,(q[0]-p[0],q[1]-p[1])))
        return min(c)
    par={}
    def find(x):
        while par.setdefault(x,x)!=x: x=par[x]
        return x
    maps=0
    for A in product((-1,0,1),repeat=4):
        a,b,c,d=A
        if abs(a*d-b*c)!=1: continue
        if any(red((a*p+b*q,c*p+d*q),per)!=red((0,0),per) for p,q in per): continue
        for s in reps(per):
            f=lambda p:(a*p[0]+b*p[1]+s[0],c*p[0]+d*p[1]+s[1])
            # E is periodic, so testing one full set of edge classes (inner covers all) is enough
            if all(E.get(frozenset(f(p) for p in e))==t for e,t in ((e,E[e]) for e in inner)):
                maps+=1
                for e in inner: 
                    x,y=find(ecl(e)),find(ecl(frozenset(f(p) for p in e))); par[x]=y
    orb={}
    for e in inner: orb.setdefault(E[e],set()).add(find(ecl(e)))
    return cfg,cnt,{t:len(o) for t,o in orb.items()},maps
def patch_check(name,p):
    """match cert patch with own lattice; returns offset and type list per edge"""
    T=[tuple(v) for v in p['terminals']]; I=[tuple(v) for v in p['interior']]
    es=[(tuple(a),tuple(b),o) for a,b,o in p['edges']]
    assert len(set(T+I))==len(T)+len(I) and len({frozenset(e[:2]) for e in es})==len(es)
    V=set(T+I); assert all(a in V and b in V for a,b,_ in es)
    per=lattice(name)[0]; good=[]
    for off in reps(per):
        E=edges_box(name,off,9); per_,vert,out=lattice(name,off)
        S={frozenset(e[:2]) for e in es}
        if not all(f in E for f in S): continue
        if not all(vert(*v) for v in V): continue
        if not all(f in S for f in E if any(v in f for v in I)): continue   # all edges at interior vertices belong to R
        good.append((off,[E[frozenset(e[:2])] for e in es]))
    return good,es,T,I
if __name__=='__main__':
    for n in('SS','EU','SU'): print(n,*structure(n,(0,0)))
    for c in('SS_7_lower','SS_7_upper','EU_10_lower','SU_18_upper'):
        C=json.load(open(B+c+'/cert.json'))
        for k,p in C['patches'].items():
            g,es,T,I=patch_check(C['lattice'],p)
            for off,ty in g:
                o={}; [o.setdefault(e[2],set()).add(t) for e,t in zip(es,ty)]
                print(c,k,'offset',off,'orbits one type:',all(len(s)==1 for s in o.values()),{t:ty.count(t) for t in set(ty)})
            if not g: print(c,k,'NO MATCH')
