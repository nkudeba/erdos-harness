import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import lat,run
from fractions import Fraction as F
old=lat.lattice
def lattice(name,off=(0,0)):
    ox,oy=off; v=lambda x,y:True
    if name in('TR','TQ'): return ((1,0),(0,1)),v,lambda x,y:[((x+1,y),'a'),((x,y+1),'a'),((x+1,y+1),'d')]
    if name=='HC': return ((1,1),(0,2)),v,lambda x,y:[((x+1,y),'H'),((x,y+1),'V' if (x-ox+y-oy)%2==0 else 'X')]
    return old(name,off)
lat.lattice=run.lattice=lattice
def st(name,off):
    per,v,out=lattice(name); c={}
    for r in lat.reps(per):
        for _,t in out(*r): c[t]=c.get(t,0)+1
    return None,c
run.structure=st; g=lambda q:3*q-q**3-1
def end(l,side,w):
    s=1 if side=='lower' else -1; h=F(1,2)
    if l=='TR': return s*(h-w[0])>0 and (w[1]==0 or side=='upper')
    if l=='TQ': return all(s*g(x)<0 for x in w)
    if l=='HC': return all(s*(h-x)>0 for x in w)
run.endcheck=end
for n in ['V_triangular_lower','V_triangular_upper','V_square_lower','V_square_upper','V_honeycomb_lower','V_honeycomb_upper']:
    sys.argv=['x',n]; run.main()
