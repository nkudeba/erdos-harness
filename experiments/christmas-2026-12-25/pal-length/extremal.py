"""Trees of words whose every prefix has palindromic length >= h(l). Used for (1) irreducible words, (2) extremal words."""
import sys
def f(m): return 0 if m==0 else m//6+(m+4)//6+1
def K(m): return 5 if m==11 else f(m)
def pl(w):
    g=[0]; suf=[]
    for e in range(1,len(w)+1):
        suf=[i-1 for i in suf if i>=1 and w[i-1]==w[e-1]]; suf+= [e-1]; suf+=([e] )   # start of palindromic suffixes; e = empty
        suf=sorted(set(suf)); g.append(1+min(g[i] for i in suf if i<e))
    return g
def tree(cond,M,show=()):
    """words (first letter 0) all of whose prefixes satisfy cond(l,PL)"""
    lev=[("0",)]; cur=["0"]; out={1:cur}
    for l in range(2,M+1):
        nxt=[]
        for w in cur:
            for c in "01":
                v=w+c
                if cond(l,pl(v)[-1]): nxt.append(v)
        cur=nxt; out[l]=cur
        if not cur: break
    return out
def extremal(m,k):
    """all words of length m, first letter 0, with PL = k, by prefix pruning PL(prefix) + K(rest) >= k"""
    cur=["0"]
    for l in range(2,m+1): cur=[w+c for w in cur for c in "01" if pl(w+c)[-1]+K(m-l)>=k]
    return cur
if __name__=="__main__":
    irr=tree(lambda l,k: l<3*k if k%2==0 else l<3*k+1,36)
    print("irreducible counts",{l:len(v) for l,v in irr.items()})
    for l in (18,24,30,23): print(l,irr[l])
    for b in range(1,8): e=extremal(6*b,2*b+1); print("length",6*b,"PL",2*b+1,"count",len(e),e if len(e)<14 else e[:14],flush=True)
    for a in range(0,8): e=extremal(6*a+2,2*a+2); print("length",6*a+2,"PL",2*a+2,"count",len(e),e if len(e)<14 else e[:14],flush=True)
