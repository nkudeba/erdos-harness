import sys,struct,random
src,out,kind,seed=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]); random.seed(seed)
b=open(src,'rb').read(); i=b.index(b'\n')+1; h=b[:i].decode().split(); r=[list(x) for x in struct.iter_unpack('<Qf',b[i:])]
k=random.randrange(len(r))
if kind=='low': r[k][1]*=0.999
elif kind=='low6': r[k][1]*=1-3e-6
elif kind=='high': r[k][1]*=1.01
elif kind=='drop': del r[k]
elif kind=='dropstart': del r[random.randrange(20)]
elif kind=='frac': h[2]=str(int(int(h[2])*(1-float(sys.argv[5]))))
elif kind=='swap': r[k][1],r[k-1][1]=r[k-1][1],r[k][1]
elif kind=='dup': r.insert(k,list(r[k]))
elif kind=='zero': r[k][1]=0.0
elif kind=='nan': r[k][1]=float('nan')
elif kind=='inf': r[k][1]=float('inf')
elif kind=='neg': r[k][1]*=-1
elif kind=='code': r[k][0]+=10**9
elif kind=='q': h[4]=str(int(h[4])*2)
h[6]=str(len(r))
open(out,'wb').write((' '.join(h)+'\n').encode()+b''.join(struct.pack('<Qf',*x) for x in r)+(b'xx' if kind=='tail' else b''))
