import sys
from solve import load
from trunc import closure_alive
from dpll import PB
from canon import decode
import trunc
n=int(sys.argv[1]); L=int(sys.argv[2]); s=n-2
m, comp, nb = load(n)
import numpy as np
codes=[int(c) for c in np.load(f'data_n{n}.npz')['codes']]
# monkeypatch run to capture solution
C=len(m); alive=[m[g]<=L for g in range(C)]
uf,_=closure_alive(C,nb,alive,s+1)
roots={};B=[-1]*C
for g in range(C):
    if alive[g]:
        r=uf.f(g); roots.setdefault(r,len(roots)); B[g]=roots[r]
cons=[]
for g in range(C):
    if not alive[g]: continue
    agg={}
    for h,w in nb[g].items():
        if alive[h] and B[h]!=B[g]: agg[B[h]]=agg.get(B[h],0)+w
    cons.append((B[g],sorted(agg.items())))
pb=PB(len(roots),cons,s); pb.probe(B[0])
low=set(B[g] for g in range(C) if alive[g] and m[g]<=n-2)
def rec():
    if all(pb.val[K]==0 for K in low): return False
    K=next((K2 for K2 in sorted(low) if pb.val[K2]<0),-1)
    if K<0: K=next((K2 for K2 in range(len(roots)) if pb.val[K2]<0),-1)
    if K<0: return True
    for v in (1,0):
        mk=len(pb.trail); pb.assign(K,v)
        if pb.propagate(mk) and rec(): return True
        pb.undo(mk)
    return False
print(rec())
def desc(g):
    adj=decode(n,codes[g]); return f"m={m[g]} degs={sorted([a.bit_count() for a in adj],reverse=True)}"
pos=[g for g in range(C) if alive[g] and pb.val[B[g]]==1]
print('positive classes by level:', {l:sum(1 for g in pos if m[g]==l) for l in range(L+1)})
print('total by level:', {l:sum(1 for g in range(C) if m[g]==l) for l in range(L+1)})
for g in pos:
    if m[g]<=n-1: print(desc(g))
