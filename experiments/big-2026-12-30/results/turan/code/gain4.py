"""Exhaustive check at n=4 (and n=5 for properties of restricted shape): is there a property f
on n vertices with f0 (= f on graphs with an isolated vertex) non-constant and s(f) <= s(f0)?"""
import itertools, numpy as np
from canon import canon, decode, pair_list
def data(n):
    d=np.load(f'data_n{n}.npz'); codes=[int(c) for c in d['codes']]; idx={c:i for i,c in enumerate(codes)}
    P=pair_list(n); nbr=[]
    for c in codes:
        adj=decode(n,c); l=[]
        for (a,b) in P:
            adj[a]^=1<<b; adj[b]^=1<<a; l.append(idx[canon(n,adj)]); adj[a]^=1<<b; adj[b]^=1<<a
        nbr.append(l)
    return codes, idx, nbr
n=4
codes,idx,nbr=data(n); codes3,idx3,nbr3=data(3)
liftmap=[idx[canon(n, decode(3,c)+[0])] for c in codes3]
cnt=0; ex=[]
for bits in range(1<<len(codes)):
    f=[(bits>>i)&1 for i in range(len(codes))]
    f0=[f[liftmap[j]] for j in range(len(codes3))]
    if len(set(f0))<2: continue
    s=max(sum(f[h]!=f[g] for h in nbr[g]) for g in range(len(codes)))
    s0=max(sum(f0[h]!=f0[g] for h in nbr3[g]) for g in range(len(codes3)))
    if s<=s0: cnt+=1; ex.append((s,s0,bits))
print('n=4: properties with f0 nonconstant and s(f) <= s(f0):', cnt, ex[:5])
