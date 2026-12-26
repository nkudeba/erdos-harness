"""Damaged and forged certificates against the author's check_cert.py (run from a copy of the data, nothing in the repository is touched)."""
import json,os,shutil,subprocess,sys,time
import numpy as np
S='C:/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/'; P='C:/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation/'
src=S+'percA_cert/SS_7_lower/'; W=S+'ref-perc/dmg/'
base=json.load(open(src+'cert.json'))
def run(tag,C,files,rng):
    d=W+tag; shutil.rmtree(d,ignore_errors=True); os.makedirs(d); json.dump(C,open(d+'/cert.json','w'))
    for n,b in files.items(): open(d+'/'+n,'wb').write(b)
    t=time.time(); r=subprocess.run([sys.executable,'-I',P+'check_cert.py',d]+[str(x) for x in rng],capture_output=True,text=True); o=(r.stdout.strip().split('\n')[-1] if r.returncode==0 else (r.stderr.strip().split('\n') or ['?'])[-1])
    print('%-28s exit %d  %s  (%.0f s)'%(tag,r.returncode,o[:150],time.time()-t),flush=True); shutil.rmtree(d)
fl=lambda i,js=range(30):{('f.%d.0.%d.bin'%(i,j)):open(src+'f.%d.0.%d.bin'%(i,j),'rb').read() for j in js}
cp=lambda:json.loads(json.dumps(base))
f3=fl(3)
if 'forge' not in sys.argv[1:]:
    run('undamaged seg 3',cp(),f3,(3,4))
    C=cp(); C['segments'][3]['patches'][0]['delta'][12]-=1000; run('delta -1000',C,f3,(3,4))
    C=cp(); C['segments'][3]['patches'][0]['delta'][12]+=20000; run('delta +20000 (budget)',C,f3,(3,4))
    g=dict(f3); a=np.frombuffer(g['f.3.0.0.bin'],'<i8').copy(); a[2+3*5+2]*=3; g['f.3.0.0.bin']=a.tobytes(); run('one flow amount x3',C:=cp(),g,(3,4))
    a=np.frombuffer(f3['f.3.0.0.bin'],'<i8').copy(); a[2],a[3]=a[3],a[2]; g['f.3.0.0.bin']=a.tobytes(); run('one move reversed',cp(),g,(3,4))
    C=cp(); C['path'][-1]=[50000,0]; run('end weight 1/2',C,f3,(3,4))
    C=cp(); C['path'][0]=[40400,40300]; run('homogeneous end uneven',C,f3,(3,4))
    C=cp(); C['lattice']='TR'; C['types']=['a','d']; run('wrong lattice TR',C,f3,(3,4))
    C=cp(); C['segments']=[s for s in C['segments'] if s['seg']!=5]; run('missing segment 5, range 5 6',C,{},(5,6))
    C=cp(); C['segments'][3]['seg'],C['segments'][4]['seg']=4,3; g={**f3,**fl(4)}; run('segments 3,4 exchanged',C,g,(3,4))
    C=cp(); C['path'][3]=[44079,24337]; run('one row moved',C,f3,(3,4))
else:
    # forgery with a negative unit U: every budget changes sign and any move out of the finest partition helps. Claim p_c >= 0.45 for (3^2,4,3,4) (false if p_c is about 0.414)
    C=cp(); p=45000; C['p']='45000/100000'; C['path']=[[p,p],[49980,0]]; C['U']=-10**7
    ty={}
    for a,b,o in C['patches']['SS_7']['edges']: ty[o]='d' if a[0]!=b[0] and a[1]!=b[1] else 's'
    C['segments']=[{'seg':0,'patches':[{'name':'SS_7','m':29,'delta':[1600000 if ty[o]=='d' else 0 for o in range(16)],'flow':'f.0.0.%d.bin'}]}]
    # all non-crossing partitions as restricted growth strings, 4 bits per terminal
    k=10; out=[]
    def rec(s,m):
        if len(s)==k:
            if not any(s[a]==s[c]!=s[b]==s[d] for a in range(k) for b in range(a+1,k) for c in range(b+1,k) for d in range(c+1,k)): out.append(sum(x<<(4*i) for i,x in enumerate(s)))
            return
        for x in range(m+1): rec(s+[x],max(m,x+1))
    rec([],0); fin=sum(i<<(4*i) for i in range(k)); T=[(fin,z,1) for z in out if z!=fin]; raw=np.array([0,len(T)]+[x for t in T for x in t],'<i8').tobytes()
    print('partitions',len(out)); run('FORGED_U_negative_p045',C,{'f.0.0.%d.bin'%j:raw for j in range(30)},())
