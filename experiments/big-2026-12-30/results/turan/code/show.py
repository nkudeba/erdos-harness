import sys
from canon import decode
n=int(sys.argv[1])
for c in map(int, sys.argv[2:]):
    adj=decode(n,c); E=[(i,j) for i in range(n) for j in range(i+1,n) if adj[i]>>j&1]
    print(c, E, sorted([a.bit_count() for a in adj],reverse=True))
