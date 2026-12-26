import json,sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lat import *; from run import job
import subprocess
# (1) the reflection of (3^3,4^2) that joins the two S classes: phi(x,y)=(-x+c(y),y), c(y)=number of triangle rows below y
E=edges_box('EU',(0,0),12); phi=lambda p:(-p[0]+(p[1]+1)//2,p[1]); inn=[e for e in E if all(max(map(abs,p))<=5 for p in e)]
print('phi automorphism, types kept:',all(E.get(frozenset(map(phi,e)))==E[e] for e in inn),'phi(p+(0,2))-phi(p)=(1,2):',all(phi((x,y+2))==(phi((x,y))[0]+1,y+2) for x in range(-3,4) for y in range(-3,4)))
print('phi maps vertical S edge (0,0)-(0,1) to',sorted(phi(p) for p in((0,0),(0,1))))
# (2) damaged deltas must fail my own test
C=json.load(open(B+'SS_7_lower/cert.json')); P=C['patches']['SS_7']; g,es,T,I=patch_check('SS',P); tp=g[0][1]
w0,w1=[[F(x,C['D']) for x in C['path'][i]] for i in(3,4)]; w0=dict(zip('sd',w0)); w1=dict(zip('sd',w1)); d0=C['segments'][3]['patches'][0]['delta']
for orb,ch in((0,0),(12,-1000),(12,-4000),(12,-20000),(15,-4000),(3,-4000)):
    d=list(d0); d[orb]+=ch; dl=[d[e[2]] for e in es]
    txt,eta=job(T,I,es,[w0[t] for t in tp],[w1[t] for t in tp],dl,29,C['U'])
    r=subprocess.run([os.path.expanduser('~/refperc/up')],input=txt,capture_output=True,text=True).stdout.strip().split('\n'); print('orbit',orb,'delta',d0[orb],'changed by',ch,'->',r[-1],'|',r[1] if len(r)>2 else '')
