import sys
from extremal import extremal,pl
from shapes import comp
co=lambda w:w.translate(str.maketrans("01","10"))
def Ua(a): return "00101"+"110010"*(a-2)+"110001011"
if __name__=="__main__":
    for a in (6,7):
        n=2*a+3; U=Ua(a); assert pl(U)[-1]==n-1 and len(U)==6*a+2
        for V in sorted(extremal(6*n-6,2*n-1)):
            for nm,X in (("same",V),("comp",co(V))):
                g=pl(U+X); m=max(g); first=next(i for i,k in enumerate(g) if k>n)
                print(f"a={a} {nm} V={comp(X):60s} max={m-n:+d} total={g[-1]-n:+d} first>n at v={first-len(U)} of {len(V)}")
