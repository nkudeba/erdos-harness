cd ~/refsaw; S=/mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/ref-saw; R=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/saw-laves
for N in 13 21 25; do timeout 1200 ./irb $R/lattices/D3464.txt $R/lower/D3464.heights $N 3 > irb$N.txt; python3 - irb$N.txt $R/lower/D3464-N25.fwd $N <<'P' >> $S/out_low.txt 2>&1
import sys
from fractions import Fraction as Q
mine={}; N=int(sys.argv[3])
for l in open(sys.argv[1]):
    m,c,d,k=map(int,l.split()); mine[c,d,m]=k
th={}
for l in open(sys.argv[2]):
    if l[0].isdigit():
        c,d,m,k=map(int,l.split()); th[c,d,m]=k
print('N',N,'entries mine',len(mine),'theirs up to N',sum(1 for k in th if k[2]<=N),'equal',mine=={k:v for k,v in th.items() if k[2]<=N and v})
n=6; x=10**7/26947504; F=[[sum(v*x**k[2] for k,v in mine.items() if k[:2]==(c,d)) for d in range(n)] for c in range(n)]
y=[1.]*n
for _ in range(3000):
    z=[sum(F[c][d]*y[d] for d in range(n))+y[c] for c in range(n)]; s=max(z); y=[a/s for a in z]
Y=[int(a*10**15) for a in y]; X=Q(10**7,26947504); E=[[sum(v*X**k[2] for k,v in mine.items() if k[:2]==(c,d)) for d in range(n)] for c in range(n)]
print('  F_N(x)y >= y exactly at x=10^7/26947504:',any(Y) and all(sum(E[c][d]*Y[d] for d in range(n))>=Y[c] for c in range(n)), [round(sum(F[c][d]*y[d] for d in range(n))/y[c],9) if y[c] else None for c in range(n)])
P
done; echo DONE >> $S/out_low.txt
