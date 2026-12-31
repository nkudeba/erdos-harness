import pickle
from canon import decode
n=10
dec=pickle.load(open('lazy2dec_n10_W11.pkl','rb'))
with open('certificate_n10.txt','w') as fh:
    fh.write('# n=10, s<=8, f(empty)=0.  Window W=11.  Each line: a class K (canonical code, edges) whose\n')
    fh.write('# probe K=1 propagates to a contradiction (given all earlier lines); K is then fixed to 0.\n')
    fh.write('# After these 381 decisions, 703 of the 705 classes with <= 8 edges are forced 0; the remaining\n')
    fh.write('# K_{1,8}+K1 and K_{1,7}+K2 are refuted by the 3 non-zero cases (see verify10.log). Replay: verify_lazy.py 10 11 N\n')
    for i,(K,v) in enumerate(dec):
        adj=decode(n,K); E=[(a,b) for a in range(n) for b in range(a+1,n) if adj[a]>>b&1]
        fh.write(f'{i+1}\t{K}\tvalue {v}\tedges {len(E)}\t{E}\n')
print(len(dec), 'decisions; values:', set(v for K,v in dec))
