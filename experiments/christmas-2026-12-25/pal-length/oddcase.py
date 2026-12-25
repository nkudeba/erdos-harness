"""Odd n = 2a+3, length 9n-13: W = U V, |U| = 6a+2, PL(U) = 2a+2, |V| = 12a+12, PL(V) = 4a+5. DFS over beginnings v of V:
prefixes of v keep PL >= h(l) (needed since the rest of V has PL <= K(rest)), prefixes of U v keep PL <= 2a+3. Print the depth."""
import sys
from extremal import pl,K,extremal
def run(a,cap=10**9):
    n=2*a+3; m=6*n-6; Us=extremal(6*a+2,2*a+2); res=[]
    for U in Us:
        cur=[""]; cnt=[]
        l=0
        while cur and l<min(m,cap):
            l+=1; nxt=[]
            for v in cur:
                for c in "01":
                    w=v+c
                    if pl(w)[-1]+K(m-l)<2*n-1: continue
                    if pl(U+w)[-1]>n: continue
                    nxt.append(w)
            cur=nxt; cnt.append(len(cur))
        res.append((U,cnt,cur[:3]))
    return n,res
for a in range(1,int(sys.argv[1])+1):
    n,res=run(a)
    for U,cnt,left in res: print(f"a={a} n={n} U={U} survivors by length of v: {cnt}  complete words left: {left}",flush=True)
