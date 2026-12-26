"""cert.py n T: CNF 'some binary word of length <= T has all prefix PL <= n and a factor of PL >= 2n-1'. Writes certs/nN_T.cnf and a DRUP proof.
Why it is right. Cut the word after the factor and right-align it: it fills positions b..T, the factor is s..T with b <= s. Letters before b are free.
x_i letters; P_ij <=> x_i..x_(j-1) is a palindrome. B_b: start (exactly one). E_jm => PL(b..j) <= m: E_j0 => B_j; for m > 0, E_jm => B_j or some i<j with P_ij and E_i(m-1).
j > b => E_jn. Conversely true prefix lengths satisfy these clauses. S_s: factor start (exactly one), S_s => b <= s.
D_jm: d(j) >= m, with d(s) = 0, d(T) >= 2n-1 and d(j) <= d(i)+1 for s <= i < j, P_ij. Such d exists iff PL(s..T) >= 2n-1 (take d = PL from s). x_(T-1)=0 by complement."""
import sys,time
from pysat.solvers import Solver
def build(n,T):
    c=[0]; cl=[]
    def nv(): c[0]+=1; return c[0]
    x=[nv() for _ in range(T)]; cl.append([-x[-1]]); P={}
    for i in range(T+1): P[i,i]=True
    for L in range(1,T+1):
        for i in range(T-L+1):
            j=i+L
            if L==1: P[i,j]=True; continue
            p=P[i,j]=nv(); a,b=x[i],x[j-1]; q=P[i+1,j-1]; cl+=[[-p,-a,b],[-p,a,-b]]
            if q is True: cl+=[[p,a,b],[p,-a,-b]]
            else: cl+=[[-p,q],[p,-q,a,b],[p,-q,-a,-b]]
    def one(v):
        cl.append(list(v)); 
        for i in range(len(v)):
            for j in range(i): cl.append([-v[i],-v[j]])
    B=[nv() for _ in range(T)]; one(B); S=[nv() for _ in range(T)]; one(S)
    A=[nv() for _ in range(T+1)]; Q=[nv() for _ in range(T+1)]          # A_j <=> b<=j ; Q_j <=> s<=j
    for V,W in((A,B),(Q,S)):
        cl+=[[-V[0],W[0]],[V[0],-W[0]],[V[T]],[-V[T],V[T-1]]]
        for j in range(1,T): cl+=[[-V[j-1],V[j]],[-W[j],V[j]],[-V[j],V[j-1],W[j]]]
    for s in range(T): cl.append([-S[s],A[s]])
    E={(j,m):nv() for j in range(T+1) for m in range(n+1)}
    for j in range(T+1):
        cl.append([-E[j,0],B[j]] if j<T else [-E[j,0]])
        for m in range(1,n+1):
            ch=[]
            for i in range(j):
                t=nv(); ch.append(t); cl.append([-t,E[i,m-1]]); p=P[i,j]
                if p is not True: cl.append([-t,p])
            cl.append([-E[j,m]]+([B[j]] if j<T else [])+ch)
        if j: cl.append([-A[j-1],E[j,n]])
    M=2*n-1; D={(j,m):nv() for j in range(T+1) for m in range(1,M+1)}
    for j in range(T+1):
        for m in range(1,M): cl.append([-D[j,m+1],D[j,m]])
    for s in range(T): cl.append([-S[s],-D[s,1]])
    for i in range(T):
        for j in range(i+1,T+1):
            p=P[i,j]; pre=[-Q[i]]+([] if p is True else [-p])
            for m in range(0,M): cl.append(pre+([D[i,m]] if m else [])+[-D[j,m+1]]) if m else None
            if M>=2: pass
    cl.append([D[T,M]]); return x,B,S,cl,c[0]
if __name__=="__main__":
    n,T=int(sys.argv[1]),int(sys.argv[2]); x,B,S,cl,N=build(n,T); t=time.time()
    with Solver(name="glucose4",bootstrap_with=cl,with_proof=True) as s:
        r=s.solve()
        if r:
            m=set(v for v in s.get_model() if v>0); b=next(i for i in range(T) if B[i] in m); f=next(i for i in range(T) if S[i] in m)
            w="".join("1" if v in m else "0" for v in x); print(f"n={n} T={T} SAT word {w[b:]} length {T-b} factor from {f-b} {time.time()-t:.0f}s"); sys.exit()
        pr=s.get_proof()
    fn=f"certs/n{n}_T{T}"
    open(fn+".cnf","w").write(f"p cnf {N} {len(cl)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in cl)); open(fn+".drup","w").write("\n".join(pr)+"\n")
    print(f"n={n} T={T} UNSAT vars {N} clauses {len(cl)} proof lines {len(pr)} {time.time()-t:.0f}s",flush=True)
