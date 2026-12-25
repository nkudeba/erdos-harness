def fact(w):
    """a shortest palindromic factorisation"""
    n=len(w); g=[0]+[10**9]*n; b=[0]*(n+1); suf=[]
    for e in range(1,n+1):
        suf=[i-1 for i in suf if i>=1 and w[i-1]==w[e-1]]+[e-1,e]
        for i in suf:
            if i<e and g[i]+1<g[e]: g[e]=g[i]+1; b[e]=i
    out=[]; e=n
    while e: out.append(w[b[e]:e]); e=b[e]
    return out[::-1]
