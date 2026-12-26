"""Writes TREES.md: every node and leaf of the two trees of PROOF.md with an explicit factorisation. Every line is verified before it is printed."""
import itertools
co=lambda w:w.translate(str.maketrans("01","10")); ispal=lambda w:w==w[::-1]
f=lambda m:0 if m==0 else m//6+(m+4)//6+1
K=lambda m:5 if m==11 else f(m)
h=lambda l:2*(l//6)+(0,1,1,2,2,2)[l%6]
def dp(w):
    g=[0]; b=[0]
    for e in range(1,len(w)+1):
        k,i=min((g[i]+1,-i) for i in range(e) if ispal(w[i:e])); g.append(k); b.append(-i)
    return g,b
def cuts(w):
    b=dp(w)[1]; e=len(w); c=[e]
    while e: e=b[e]; c.append(e)
    return c[::-1]
def dots(w):
    c=cuts(w); p=[w[a:b] for a,b in zip(c,c[1:])]; assert all(map(ispal,p)); return ".".join(p),len(p)
PL=lambda w:dp(w)[0][-1]
red=lambda l,k:l>=3*k if k%2==0 else l>=3*k+1
E11=['00101100101','01011001011','10100110100','11010011010']
out=[]; P=out.append
def explore(x,u,leaf,I):
    N0,L0=[],[]; st=["0"]
    while st:
        v=st.pop()
        if v==x: continue
        if leaf(len(v),PL(v)): L0.append(v)
        else: N0.append(v); st+=[v+"1",v+"0"]
    B={}
    for i in I:
        T=x+u*i; N,L=[u[:t] for t in range(6)],[]
        for t in range(6):
            st=[u[:t]+co(u[t])]
            while st:
                s=st.pop()
                if leaf(len(T+s),PL(T+s)): L.append(s)
                else: N.append(s); st+=[s+"1",s+"0"]
        B[i]=(sorted(N),sorted(L))
    return sorted(N0),sorted(L0),B
def rel(x,u,s,kap):
    """factorisation of x u^i s valid for every i >= 3: trunk prefix without its last d letters (2i + c palindromes), then explicit palindromes"""
    best=None; T=x+u*3; n=len(T)
    for d in range(0,19):
        w=(T+s)[n-d:]
        if not w: cand=(kap[n-d],d,"")
        else: q,k=dots(w); cand=(kap[n-d]+k,d,q)
        if best is None or cand[0]<best[0]: best=cand
    k,d,q=best
    for i in range(3,9): assert PL(x+u*i+s)<=k-6+2*i
    assert k==PL(T+s),(s,k,PL(T+s))
    return k-6,d,q,kap[n-d]-6
def trunk(name,x,u):
    P(f"\n**Trunk prefixes.** {name}(l) is the prefix of length l of {x} ({u})^inf. {name}(l + 18) is {name}(l) followed by three equal rotations of {u}, so Lemma 2 gives it 6 more\npalindromes, and so on.\n")
    T=x+u*12; kap={}; a=len(x)
    for l in range(a,a+18):
        q,k=dots(T[:l]); P(f"    l = {l:2d}: {k:2d}  {q}"); kap[l]=k
    for l in range(a,a+12): assert kap[l+6]==kap[l]+2
    return {l:PL(T[:l]) for l in range(1,60)}
def fmt(name,k,d,q,c): return f"{name}(L-{d}) [{c:+d}] . {q}" if q else f"{name}(L-{d}) [{c:+d}]"
P("# Trees for Theorem 2 and Lemma 3 of PROOF.md\n\nMade by `trees_table.py`, which verifies each line. Dots separate palindromes. Only upper bounds on PL are used. Words are up to complement, first letter 0.\nIn the periodic tables i >= 3 is any number of periods, L is the length of the trunk word, and `X(L-d) [c]` means: the trunk prefix of length L - d, a product of 2i + c palindromes.\nThe same trees occur for i = 1 and 2, where `check_all.py` checks the bounds directly (for Lemma 3 also i = 0).")
# ---- Theorem 2
x,u="001011","100101"; N0,L0,B=explore(x,u,red,range(0,7)); assert all(B[i]==B[3] for i in range(1,7))
P("\n## 1. Theorem 2: trunk T_i = 001011 (100101)^i\n\nA leaf of length l with k palindromes is good: l >= 3k (k even), l >= 3k + 1 (k odd). A node must satisfy k <= f(l), or k <= 5 when l = 11.")
kap=trunk("T",x,u)
def table(title,ws,cond):
    P(f"\n### {title}\n")
    row=[]
    for w in ws: q,k=dots(w); assert cond(len(w),k),w; row.append(q)
    for j in range(0,len(row),4): P("    "+"   ".join(f"{r:<27s}" for r in row[j:j+4]).rstrip())
table(f"Leaves before the trunk word 001011 ({len(L0)})",L0,red)
table(f"Nodes before the trunk word 001011 ({len(N0)})",N0,lambda l,k:k<=K(l))
table(f"i = 0: leaves after 001011 ({len(B[0][1])})",[x+s for s in B[0][1]],red)
table(f"i = 0: nodes after 001011 ({len(B[0][0])})",[x+s for s in B[0][0]],lambda l,k:k<=K(l))
P(f"\n### i >= 3: leaves T_i s ({len(B[3][1])}), L = 6i + 6\n\n    s, number of palindromes minus 2i, length minus 6i, factorisation\n")
for s in B[3][1]: k,d,q,c=rel(x,u,s,kap); assert red(6+len(s)+18,k+6); P(f"    {s:<17s} {k:d}  {6+len(s):2d}  {fmt('T',k,d,q,c)}")
P(f"\n### i >= 3: nodes T_i s ({len(B[3][0])})\n\n    s, number of palindromes minus 2i, f(length) minus 2i, factorisation\n")
for s in B[3][0]: k,d,q,c=rel(x,u,s,kap); F=f(6+len(s)+18)-6; assert k<=F; P(f"    {s or '(empty)':<17s} {k:d}  {F}  {fmt('T',k,d,q,c)}")
P("\n### Leaf p followed by a word q of E\n\nNeeded: PL(pq) <= f(|p| + 11). If PL(p) + 5 <= f(|p| + 11) nothing is to be shown. For each remaining p the four words q:\n")
def tight(p): return PL(p)+5>f(len(p)+11)
for ttl,ws in (("before 001011",[p for p in L0 if tight(p)]),("i = 0",[x+s for s in B[0][1] if tight(x+s)])):
    P(f"\n{ttl}:\n")
    for p in ws:
        for e in E11: q,k=dots(p+e); assert k<=f(len(p)+11); P(f"    {q}   ({k} <= {f(len(p)+11)})")
P("\ni >= 3 (suffix after T_i, number minus 2i, bound minus 2i, factorisation):\n")
for s in B[3][1]:
    if tight(x+u*3+s):
        for e in E11: k,d,q,c=rel(x,u,s+e,kap); F=f(24+len(s)+11)-6; assert k<=F; P(f"    {s}+{e}  {k} <= {F}  {fmt('T',k,d,q,c)}")
# ---- Lemma 3
x,u="00101110","010110"; sred=lambda l,k:k<h(l); N0,L0,B=explore(x,u,sred,range(0,7)); assert all(B[i]==B[0] for i in range(0,7))
Ua=lambda a:"00101"+"110010"*(a-2)+"110001011"
P("\n## 2. Lemma 3: trunk S_i = 00101110 (010110)^i\n\nA leaf of length l has k < h(l) palindromes, h(6c + r) = 2c + (0, 1, 1, 2, 2, 2). A node matters only if its length is 6a + 2; then it is U_a or has at most 2a + 1 palindromes.")
kap=trunk("S",x,u)
table(f"Leaves before the trunk word 00101110 ({len(L0)})",L0,sred)
P(f"\n### Nodes before the trunk word ({len(N0)})\n"); 
for j in range(0,len(N0),6): P("    "+"   ".join(f"{r:<16s}" for r in N0[j:j+6]).rstrip())
P("\nOf length 6a + 2: "+", ".join(f"{dots(v)[0]} ({PL(v)})" for v in N0 if len(v)%6==2)+".")
P(f"\n### Leaves S_i s, i >= 3 ({len(B[3][1])}), L = 6i + 8\n\n    s, number of palindromes minus 2i, h(length) minus 2i, factorisation\n")
for s in B[3][1]: k,d,q,c=rel(x,u,s,kap); H=h(26+len(s))-6; assert k<H; P(f"    {s:<12s} {k}  {H}  {fmt('S',k,d,q,c)}")
P(f"\n### Nodes S_i s ({len(B[3][0])})\n"); N=B[3][0]
for j in range(0,len(N),7): P("    "+"   ".join(f"{(r or '(empty)'):<12s}" for r in N[j:j+7]).rstrip())
P("\nOf length 6a + 2 (a = i + 1 + |s|/6), number minus 2a:\n")
for s in N:
    if (8+len(s))%6==2:
        a3=(26+len(s))//6; k,d,q,c=rel(x,u,s,kap); w=x+u*3+s; lab="= U_a" if w==Ua(a3) else ""; assert lab or k+6<=2*a3+1; P(f"    {s or '(empty)':<12s} {k+6-2*a3:+d}  {lab or fmt('S',k,d,q,c)}")
P("\n### Leaf p of length 6(a - 2) + 3 followed by a word q of E\n\nNeeded: at most 2a + 1 palindromes, unless the word is listed in Lemma 3. Leaves with PL(p) + 5 <= 2a + 1 need nothing.\n")
exc=[]
for p in L0+[x+u*i+s for i in range(3) for s in B[i][1]]:
    if len(p)%6==3:
        a=(len(p)+11)//6
        if PL(p)+5>2*a+1:
            for e in E11:
                q,k=dots(p+e)
                if k>2*a+1: exc.append(p+e); P(f"    {q}   ({k} = 2a + 2, a = {a}: {'U_a' if p+e==Ua(a) else 'the extra word of a = 3' if p+e=='00101100101011001011' else 'a = '+str(a)})")
                elif p in L0: P(f"    {q}   ({k} <= {2*a+1})")
P("\nS_i s followed by q, i >= 3, number minus 2a:\n")
for s in B[3][1]:
    if (8+len(s))%6==3 and PL(x+u*3+s)+5>2*((26+len(s)+11)//6)+1:
        for e in E11:
            a3=(26+len(s)+11)//6; k,d,q,c=rel(x,u,s+e,kap); w=x+u*3+s+e; assert k+6<=2*a3+1 or w==Ua(a3); P(f"    {s}+{e}  {k+6-2*a3:+d}  {'= U_a' if w==Ua(a3) else fmt('S',k,d,q,c)}")
open("TREES.md","w",encoding="utf8",newline="\n").write("\n".join(l.rstrip() for l in out)+"\n"); print(len(out),"lines; words with PL 2a+2 from leaf + E:",sorted(set(exc)))
