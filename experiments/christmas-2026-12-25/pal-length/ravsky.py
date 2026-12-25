"""Finite checks for K(m) <= f(m), m != 11, K(11) = 5 (see PROOF.md, Theorem 2)."""
import itertools
def f(m): return 0 if m==0 else m//6+(m+4)//6+1
def pl(w):
    g=[0]; suf=[]
    for e in range(1,len(w)+1):
        suf=[i-1 for i in suf if i>=1 and w[i-1]==w[e-1]]+[e-1,e]; g.append(1+min(g[i] for i in suf if i<e))
    return g
def red(l,k): return l>=3*k if k%2==0 else l>=3*k+1
# (0) arithmetic of f: f(x+l) >= f(x)+k for every reducible (l,k), x>=1
for x in range(1,60):
    for k in range(1,30):
        for l in range(1,120):
            if red(l,k): assert f(x+l)>=f(x)+k and f(l)>=k
# (1) palindromes in (100101)^inf have length <= 4
P="100101"*6; assert max(e-s for s in range(36) for e in range(s+1,37) if P[s:e]==P[s:e][::-1])==4
# (2) irreducible tree: trunk and branches
Tr="001011"+"100101"*60
def branches(i):
    """minimal reducible and irreducible words that leave the trunk between |T_i| and |T_{i+1}|, as suffixes s after T_i = 001011(100101)^i"""
    base=Tr[:6+6*i]; irr=[]; mred=[]; g=pl(Tr[:6+6*i+6])
    for t in range(6):
        w=base+Tr[len(base):len(base)+t]; c="10"[int(Tr[len(w)])]; stack=[w+c]
        while stack:
            v=stack.pop(); k=pl(v)[-1]
            if red(len(v),k): mred.append((v[len(base):],k-2*i)); continue
            irr.append((v[len(base):],k-2*i)); assert len(v)<len(base)+80
            stack+= [v+"0",v+"1"]
    return sorted(irr),sorted(mred)
B=[branches(i) for i in range(0,14)]
i1=next(i for i in range(14) if all(B[j]==B[i] for j in range(i,14)))
print("branch sets constant from i =",i1,"; irreducible side words",len(B[i1][0]),"longest",max(len(s) for s,_ in B[i1][0]),"; minimal reducible",len(B[i1][1]),"longest",max(len(s) for s,_ in B[i1][1]))
# trunk itself: PL(prefix) and irreducibility
g=pl(Tr); assert all(g[l+6]==g[l]+2 for l in range(6,300)); assert all(not red(l,g[l]) for l in range(1,300)); assert all(g[l]<=f(l) for l in range(1,300))
print("trunk: PL(l+6)=PL(l)+2 from l=6, irreducible, PL<=f")
# words that never enter the trunk T_0=001011 : finite part
fin=[];mr0=[];stack=["0"]
while stack:
    v=stack.pop()
    if v=="001011": continue
    k=pl(v)[-1]
    if red(len(v),k): mr0.append(v); continue
    fin.append(v); assert len(v)<60; stack+=[v+"0",v+"1"]
print("irreducible words that never reach 001011:",len(fin),"longest",max(map(len,fin)),"; minimal reducible",len(mr0),"longest",max(map(len,mr0)))
# (3) irreducible words satisfy PL<=f, except length 11
E11=[ "".join(t) for t in itertools.product("01",repeat=11) if pl("".join(t))[-1]>f(11)]
print("length 11 words with PL>4:",E11,{pl(e)[-1] for e in E11})
bad=[v for v in fin if pl(v)[-1]>f(len(v)) and len(v)!=11]
for i in range(0,14):
    for s,k in B[i][0]:
        l=6+6*i+len(s)
        if k+2*i>f(l) and l!=11: bad.append((i,s))
print("irreducible words above f (length != 11):",bad)
# (4) remainder of length 11
bad=[]
for v in mr0:
    for e in E11:
        if pl(v+e)[-1]>f(len(v)+11): bad.append((v,e))
vals={}
for i in range(0,14):
    for s,k in B[i][1]:
        for e in E11:
            q=pl(Tr[:6+6*i]+s+e)[-1]
            if q>f(6+6*i+len(s)+11): bad.append((i,s,e))
            vals.setdefault((s,e),{})[i]=q-2*i
print("reducible prefix + bad 11-word above f:",bad)
S1={s for s,_ in B[i1][1]}; vals={k:d for k,d in vals.items() if k[0] in S1}
print("those values shift by 2 per period from i =",min(i for i in range(1,14) if all(len({q for j,q in d.items() if j>=i})==1 for d in vals.values())))
