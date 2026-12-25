"""V' = 100111010(001101)^(a-2)001110100, |V'| = 6a+6. Tree of continuations v with PL(V' v prefix) + K(rest) >= 4a+5."""
from extremal import pl,K
from ravsky_core import fact
for a in range(2,12):
    Vp="100111010"+"001101"*(a-2)+"001110100"; assert len(Vp)==6*a+6
    ok=all(k+K(12*a+12-l)>=4*a+5 for l,k in enumerate(pl(Vp)) if l); leaves=[]; st=[""]; deep=0
    while st:
        v=st.pop(); w=Vp+v; l=len(w)
        if l>12*a+12: print("reached the end"); break
        k=pl(w)[-1]
        if k+K(12*a+12-l)<4*a+5: leaves.append((v,k-2*a,[p for p in fact(w)][-6:])); continue
        deep=max(deep,len(v)); st+=[v+"0",v+"1"]
    print(f"a={a} PL(V')-2a={pl(Vp)[-1]-2*a} V' itself ok={ok}; tree depth {deep}; leaves {[(v,k) for v,k,_ in sorted(leaves)]}")
    if a==5:
        for v,k,F in sorted(leaves): print("    leaf",v,"last palindromes",F)
