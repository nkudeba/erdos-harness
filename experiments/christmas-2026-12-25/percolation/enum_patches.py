import sys
from regions import *
def canon(I,per):
    # translate by period lattice so that the lexicographically smallest representative is used
    best=None
    for v in I:
        t=per(v); s=tuple(sorted((x-t[0],y-t[1]) for x,y in I))
        if best is None or s<best: best=s
    return best
PER={'EU':lambda v:(v[0],v[1]-v[1]%2),'SS':lambda v:(v[0]-v[0]%2,v[1]-v[1]%2),'ST':lambda v:(v[0]-v[0]%2,v[1]-v[1]%2)}
def persh(v):
    # Gamma = {a+3b = 0 mod 7}; move v to a representative with b=0
    a,b=v; r=(a+3*b)%7; return (a-r,b)
PER['SH']=PER['SU']=PER['SX']=PER['SC']=persh
def run(name,maxI,kmax):
    adj,E=graph(name); start=[(0,0),(1,0),(0,1),(1,1)] if name not in('SH','SU','SX','SC') else [(i,0) for i in range(7)]
    start=[v for v in start if v in adj]
    lev={canon([v],PER[name]) for v in start}; seen=set(lev); res=[]
    for n in range(1,maxI+1):
        nxt=set()
        for I in lev:
            V=set(I)
            for v in I: V|=set(adj[v])
            closed={v for v in V if all(u in V for u in adj[v])}
            k=len(V)-len(closed)
            if k>kmax: continue
            e=sum(1 for f in E if f<=V)
            res.append((k,-e,len(closed),tuple(sorted(closed))))
            if n<maxI:
                for v in I:
                    for u in adj[v]:
                        if u not in I: nxt.add(canon(I+(u,),PER[name]))
        lev=nxt-seen; seen|=nxt
    out={}
    for r in sorted(set(res)): out.setdefault(r[0],[]).append(r)
    done=set()
    for k in sorted(out):
        c=0
        for k_,e,i,I in out[k]:
            key=canon(I,PER[name])
            if key in done: continue
            done.add(key)
            try: R=region(name,I); a=len(autos(R))
            except Exception as ex: continue
            
            if len(sys.argv)>5 and a<int(sys.argv[5]): continue
            print(name,'k',k,'e',-e,'I',i,'aut',a,list(key)); c+=1
            if c>=int(sys.argv[4]): break
run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
