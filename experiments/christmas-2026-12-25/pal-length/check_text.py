"""Checks the displayed identities and inequalities of PROOF.md one by one, with a PL routine written differently (definition, memoised on suffixes)."""
from functools import lru_cache
import random
if not __debug__: raise SystemExit("refused: python -O would switch off the asserts that decide here")
def PL(w):
    n=len(w); D=[0]*(n+1)
    for s in range(n-1,-1,-1): D[s]=1+min(D[e] for e in range(s+1,n+1) if w[s:e]==w[s:e][::-1])
    return D[0]
co=lambda w:w.translate(str.maketrans("01","10"))
f=lambda m:0 if m==0 else m//6+(m+4)//6+1
K=lambda m:5 if m==11 else f(m)
random.seed(5)
for _ in range(4000):                                    # Lemma 1
    w="".join(random.choice("01") for _ in range(random.randint(1,16))); i=random.randint(0,len(w)); assert PL(w[i:])<=PL(w[:i])+PL(w)
for a in range(2,14):                                    # section 4
    n=2*a+3; Ua="00101"+"110010"*(a-2)+"110001011"; Q="100111010"+"001101"*(a-2)+"001110"
    assert len(Ua)==6*a+2==3*n-7 and Ua[::-1]==co(Ua)=="11010"+"001101"*(a-2)+"001110100" and PL(Ua)==2*a+2
    assert "1001"+co(Ua)==Q+"100" and len(Q)==6*a+3 and PL(Q)<=2*a+1
    assert 12*a+12+6*a+2==9*n-13 and f(12*a+7)==4*a+3 and f(12*a+5)==4*a+2 and all(f(x)<=2*a+2 for x in range(6*a+6)) and all(K(x)<=2*a+1 for x in range(6*a+2))
    assert ("1111"+co(Ua)).startswith("111111") and ("0110"+co(Ua)).startswith("0110110") and ("0000"+co(Ua)).startswith("0000110")
    for t in range(6*a+6): assert (2*a+1)+1+K(6*a+5-t)<=4*a+4
X="00101100101011001011"; assert X[::-1]==co(X)
V=lambda m:"011000101"+"110010"*m+"110001011"
def dpot(m): return [0,1,2,2,1,2,2,3,3]+[3+-(-(p-9)//3) for p in range(9,18+6*m)]+[2*m+7]
for m in (4,5,6,7,8):                                    # Lemma 5, all palindromes, for several m
    w=V(m); d=dpot(m); assert len(d)==len(w)+1
    assert all(d[e]<=d[s]+1 for s in range(len(w)) for e in range(s+1,len(w)+1) if w[s:e]==w[s:e][::-1])
for n in range(6,60):                                    # Proposition 6
    k=(n-5)//2 if n%2 else (n-4)//2; U=("001101"*k+"001110100") if n%2 else ("101001"*k+"110100"); W=U+V(n-4); c=len(U)+2
    assert len(U)==3*n-6 and len(W)==9*n-12 and c==3*n-4
    assert ("0110"+U[::-1])==("011000101"+"110010"*k+("1100" if n%2 else "1"))==V(n-4)[:len(U)+4]
    Z=W[:2*c]; assert Z==Z[::-1]; assert W[c-5+0:c][-5:]=="10001"
    assert all(K(x)<=n-1 for x in range(3*n-4)) and (n%2==0 or K(3*n-4)==n-1) and len(W)-2*c==3*n-4
    if n%2==0: assert W[2*c:]=="10010"+"110010"*(k-1)+"110001011"
    if n<=24: assert max(PL(W[:e]) for e in range(1,len(W)+1))==n and PL(V(n-4))==2*n-1
for n in range(4,80):
    m=lambda k: 0 if k==0 else 1 if k==1 else 11 if k==5 else 3*k-3 if k%2 else 3*k-4
    assert all(K(m(k))>=k and all(K(x)<k for x in range(m(k))) for k in (n-1,n,2*n-1,2*n))
    if n>=7: assert m(n-1)+m(2*n-1)==9*n-12-(n%2) and m(n)+m(2*n)>=9*n-8
print("all displayed identities of PROOF.md hold in the tested ranges")
