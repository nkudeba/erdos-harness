cd ~/refsaw; S=/mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/ref-saw; R=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/saw-laves
for N in 20 34; do timeout 1200 ./irb $R/lattices/D33344.txt $R/lower/D33344.heights $N 3 > irc$N.txt; python3 - irc$N.txt $R/lower/D33344-N34.fwd $N <<'P' >> $S/out_low.txt 2>&1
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
n=3; x=10**7/21137769; F=[[sum(v*x**k[2] for k,v in mine.items() if k[:2]==(c,d)) for d in range(n)] for c in range(n)]
y=[1.]*n
for _ in range(3000):
    z=[sum(F[c][d]*y[d] for d in range(n))+y[c] for c in range(n)]; s=max(z); y=[a/s for a in z]
Y=[int(a*10**15) for a in y]; X=Q(10**7,21137769); E=[[sum(v*X**k[2] for k,v in mine.items() if k[:2]==(c,d)) for d in range(n)] for c in range(n)]
print('  F_N(x)y >= y exactly at x=10^7/21137769:',any(Y) and all(sum(E[c][d]*Y[d] for d in range(n))>=Y[c] for c in range(n)), [round(sum(F[c][d]*y[d] for d in range(n))/y[c],9) if y[c] else None for c in range(n)])
P
done; echo DONE2 >> $S/out_low.txt
cd ~/sawB/big && sha256sum *-plain.cert D33434-K30-H9-A4.cert D33344-K28-H9-A4.cert D33336-K26-H9-A4.cert D3464-K22-H6-A4.cert Dkagome-K22-H6-A4.cert D488-K17-H4-A4.cert D4612-K15-H4-A4.cert D31212-K14-H4-A4.cert > /mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/ref-saw/out_sha.txt; ls -la --time-style=+%H:%M *.cert | awk '{print $6,$7}' >> /mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/ref-saw/out_sha.txt
