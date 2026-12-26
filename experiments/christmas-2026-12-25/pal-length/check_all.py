"""All finite checks used in PROOF.md. No external packages. Runs in well under a minute."""
import itertools,sys
from ravsky_core import fact
if not __debug__: raise SystemExit("refused: python -O would switch off the asserts that decide here")
co=lambda w:w.translate(str.maketrans("01","10"))
ispal=lambda w:w==w[::-1]
def f(m): return 0 if m==0 else m//6+(m+4)//6+1
def K(m): return 5 if m==11 else f(m)
def pl(w):
    g=[0]; suf=[]
    for e in range(1,len(w)+1):
        suf=[i-1 for i in suf if i>=1 and w[i-1]==w[e-1]]+[e-1,e]; g.append(1+min(g[i] for i in suf if i<e))
    return g
PL=lambda w:pl(w)[-1]
print("== Run lemma: u^3 is a product of 6 palindromes for the 12 rotations")
for b in ("001101","110010"):
    for r in range(6):
        u=b[r:]+b[:r]; assert PL(u*3)<=6
print("   ok")
def cut_in_run(w,a,b):
    """a shortest factorisation of w has a cut in [a,b]"""
    c=0
    for p in fact(w):
        if a<=c<=b: return True
        c+=len(p)
    return a<=c<=b
print("== arithmetic of f")
red=lambda l,k: l>=3*k if k%2==0 else l>=3*k+1
for k in range(1,13):
    for l in range(1,80):
        if red(l,k):
            assert f(l)>=k
            assert all(f(x+l)>=f(x)+k for x in range(1,40))
print("   ok")
print("== Theorem 2: tree of prefixes")
def explore(x,u,leaf,I,start=("0",)):
    """Tree with trunk x u^i. Returns nodes and leaves of the finite part before x, and for each i the nodes and leaves that branch off after x u^i."""
    N0=[];L0=[];st=list(start)
    while st:
        v=st.pop()
        if v==x: continue
        if leaf(len(v),PL(v)): L0.append(v); continue
        N0.append(v); assert len(v)<60,v; st+=[v+"0",v+"1"]
    B={}
    for i in I:
        T=x+u*i; N=[];L=[]
        for t in range(6):
            if t: N.append(u[:t])
            st=[u[:t]+co(u[t])]
            while st:
                s=st.pop(); k=PL(T+s)
                if leaf(len(T+s),k): L.append(s); continue
                N.append(s); assert len(s)<60,(i,s); st+=[s+"0",s+"1"]
        N.append(""); B[i]=(sorted(N),sorted(L))
    return N0,L0,B
E11=["".join(t) for t in itertools.product("01",repeat=11) if PL("".join(t))>4]
assert E11==['00101100101','01011001011','10100110100','11010011010'] and all(PL(e)==5 for e in E11)
x,u="001011","100101"; I=range(0,9)
N0,L0,B=explore(x,u,red,I)
assert all(B[i]==B[3] for i in range(3,9))
assert all(PL(v)<=K(len(v)) for v in N0); assert all(PL(v+e)<=f(len(v)+11) for v in L0 for e in E11)
for i in I:
    T=x+u*i
    for s in B[i][0]:
        assert PL(T+s)<=K(len(T+s))
        if i>=3: assert PL(T+s)<=f(len(T+s)) and cut_in_run(T+s,6,6+6*i)
    for s in B[i][1]:
        assert red(len(T+s),PL(T+s)); 
        if i>=3: assert cut_in_run(T+s,6,6+6*i)
        for e in E11:
            assert PL(T+s+e)<=f(len(T+s)+11)
            if i>=3: assert cut_in_run(T+s+e,6,6+6*i)
print("   ok: finite part",len(N0),"nodes",len(L0),"leaves; per period",len(B[3][0]),"nodes",len(B[3][1]),"leaves, longest side word",max(map(len,B[3][1])))
print("== Lemma 3: words of length 6a+2 with PL 2a+2 (a>=4) are U_a and its complement")
h=lambda l:(lambda c,r:2*c+(0,1,1,2,2,2)[r])(*divmod(l,6))
for a in range(1,30): assert all(f(6*a+2-l)==2*a+2-h(l) for l in range(1,6*a+2))
Ua=lambda a:"00101"+"110010"*(a-2)+"110001011"
x,u="00101110","010110"; sred=lambda l,k:k<h(l)
N0,L0,B=explore(x,u,sred,range(0,12))
i0=next(i for i in range(12) if all(B[j]==B[i] for j in range(i,12))); print("   branch sets constant from i =",i0,"nodes",len(B[i0][0]),"leaves",len(B[i0][1]),"longest",max(map(len,B[i0][1])),"; finite part",len(N0),len(L0)); assert i0<=3; i0=3   # cuts in the run are used from 3 periods on
exc=[]
def final(w,where,i=None):
    """w has length 6a+2: must be U_a or have PL<=2a+1"""
    if len(w)%6!=2: return
    a=len(w)//6
    if PL(w)>=2*a+2:
        if a>=2 and w==Ua(a): return
        exc.append((a,w))
    elif i is not None and i>=i0: assert cut_in_run(w,len(x),len(x)+6*i)
for v in N0: final(v,"N0")
for i in B:
    for s in B[i][0]: final(x+u*i+s,"B",i)
    if i>=i0:
        for s in B[i][1]: assert cut_in_run(x+u*i+s,len(x),len(x)+6*i)
# leaves whose remainder has length 11 (l = 3 mod 6)
for v in L0:
    if len(v)%6==3:
        for e in E11: final(v+e,"L0+11")
for i in B:
    for s in B[i][1]:
        if (len(x)+len(s))%6==3:
            for e in E11: final(x+u*i+s+e,"B+11",i)
print("   exceptions with a<4 or wrong:",sorted(set(exc)))
print("== odd case: Q=100111010(001101)^(a-2)001110 has PL<=2a+1")
for a in range(2,12):
    Q="100111010"+"001101"*(a-2)+"001110"; assert len(Q)==6*a+3 and PL(Q)<=2*a+1
    if a>=3: assert cut_in_run(Q,9,9+6*(a-2))
print("   ok")
print("== Lemma 5: PL(V_m) = 2m+7, by a local potential")
V=lambda m:"011000101"+"110010"*m+"110001011"
for m in (4,5):
    w=V(m); g=pl(w); assert g[-1]==2*m+7
    L=max(e-s for s in range(len(w)) for e in range(s+1,len(w)+1) if ispal(w[s:e])); print("   m =",m,"longest palindrome",L)
    assert all(g[p+6]==g[p]+2 for p in range(9,9+6*(m-1)+1))     # potential is periodic in the run
    print("   potential on V_%d:"%m,g)
assert pl(V(5))[:9+6*4+1]==pl(V(4))[:9+6*4+1] and [t-2 for t in pl(V(5))[9+6*5:]]==pl(V(4))[9+6*4:]
print("== W_n")
def U(n): return "001101"*((n-5)//2)+"001110100" if n%2 else "101001"*((n-4)//2)+"110100"
for n in range(4,131):
    w=U(n)+V(n-4); Z=U(n)+"0110"+U(n)[::-1]
    assert len(U(n))==3*n-6 and w.startswith(Z) and ispal(Z) and len(Z)==6*n-8
    if n<=80:
        P=max(pl(w)); assert PL(V(n-4))==2*n-1
        if n not in (5,): assert len(w)==9*n-12 and P==n,(n,P)
    if n%2==0 and n>=6: 
        R=w[len(Z):]; k=(n-4)//2; assert R=="10010"+"110010"*(k-1)+"110001011" and len(R)==3*n-4
        if n<=80: assert PL(R)<=n-1
print("   ok: n=4..80 (P,F-factor), shape to 130;  n=5:",len(U(5)+V(1)),max(pl(U(5)+V(1))))
print("== small cases")
def F(w): return max(max(pl(w[s:])) for s in range(len(w)))
def extremal(m,k):
    cur=["0","1"]
    for l in range(2,m+1): cur=[w+c for w in cur for c in "01" if PL(w+c)+K(m-l)>=k]
    return [w for w in cur if PL(w)==k]
def survivors(n,lu,lv):
    Us=[u for u in extremal(lu,n-1) if u[0]=="0"]; Vs=extremal(lv,2*n-1)
    return len(Us),len(Vs),[u+v for u in Us for v in Vs if max(pl(u+v))<=n]
print("   n=3, length 2+11:",survivors(3,2,11)); print("   n=6, length 11+30:",survivors(6,11,30))
s5=survivors(5,8,24); print("   n=5, length 8+24:",s5)
print("   n=9 with the extra word U:",[1 for v in extremal(48,17) if max(pl("00101100101011001011"+v))<=9])
for n,w in ((1,"0"),(2,"0010011"),(5,s5[2][0]),(3,None)):
    if w is None:
        w=next(w for w in ("".join(t) for t in itertools.product("01",repeat=14)) if max(pl(w))==3 and F(w)==5)
    print("   witness n=%d length %d: %s  P=%d F=%d"%(n,len(w),w,max(pl(w)),F(w)))
for n in (4,6,7,8,9,10,11,12): w=U(n)+V(n-4); assert (max(pl(w)),F(w),len(w))==(n,2*n-1,9*n-12)
print("   W_n, n=4,6..12: P=n, F=2n-1 over all factors, length 9n-12")
print("   R (n=6,8): PL",[PL("10010"+"110010"*(k-1)+"110001011") for k in (1,2)],"<= 5, 7")
