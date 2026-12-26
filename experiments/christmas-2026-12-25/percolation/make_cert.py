"""Driver: exploratory path (from an ODE log) -> rational path -> segment certificates (subst2 cert) -> cert.json
usage: make_cert.py NAME LATTICE lower|upper LOG[+LOG] margin "tau:patches:m,tau:patches:m,..."  [jobs]
The last argument lists the segments from the solved end (tau=0) to the homogeneous end (tau=1): each item gives the END tau of a segment."""
import sys, os, re, json, subprocess, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); WH = '/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation'
sys.path.insert(0, HERE)
import regions as R
def wsl(cmd): return subprocess.run(['wsl', '--', 'bash', '-c', cmd], capture_output=True, text=True, env={**os.environ, 'MSYS_NO_PATHCONV': '1'})
def main():
    name, lat, side, log, margin, spec = sys.argv[1:7]; jobs = int(sys.argv[7]) if len(sys.argv) > 7 else 4; margin = float(margin)
    types = R.LAT[lat]['types']; Lm = R.LAT[lat]['L']; txt = wsl('cat ~/percA/log/%s' % log).stdout
    logs = log.split('+'); txts = [wsl('cat ~/percA/log/%s' % l).stdout for l in logs]
    def parse(t):
        a = re.search(r'w1((?: [\d.]+)+) p=([\d.]+)', t); w = [float(x) for x in a.group(1).split()]
        return w, [[float(x) for x in m.split()] for m in re.findall(r'tau=.* w:((?: [-\d.]+)+)', t)][:-1], float(a.group(2))
    w1, mids, p = parse(txts[-1]); N = len(mids)+1; tau = [i/N for i in range(N+1)]; W = [w1]+mids+[[p*l for l in Lm]]
    # LOG = "START+MAIN": MAIN begins where the first step of START ended; that first stretch covers tau in [0, t0]
    w0, t0 = w1, 0.0
    if len(logs) == 2:
        w0 = [float(x) for x in re.search(r'START((?: [\d.]+)+)', txts[0]).group(1).split()]
        q = next(q for q in range(len(types)) if w0[q] == 0); t0 = w1[q]/(p*Lm[q] if Lm[q] else 1)
    sg = 1 if side == 'lower' else -1; pf = round(p-sg*margin, 4); D = 100000
    e1 = 2e-4                      # the solved end is moved slightly off criticality, the other end from p to pf
    def lag(t, ys):                # quadratic through the three nearest nodes
        i = min(range(len(tau)-2), key=lambda j: abs(tau[j+1]-t)); x = tau[i:i+3]; y = ys[i:i+3]
        return sum(y[a]*__import__('math').prod((t-x[b])/(x[a]-x[b]) for b in range(3) if b != a) for a in range(3))
    items = [z.split(':') for z in spec.split(',')]; ts = [0.0]+[float(z[0]) for z in items]; rows = []
    for t in ts:
        row = []
        for q in range(len(types)):
            v = w0[q]+(w1[q]-w0[q])*t/t0 if t < t0 else lag((t-t0)/(1-t0), [w[q] for w in W])
            v += (0.6*t+0.4*t**0.5)*(pf-p)*Lm[q]
            if w0[q] > 0: v -= sg*e1*(1-t)
            if t == 1: v = pf*Lm[q]
            row.append(max(0, round(v*D)))
        rows.append(row)
    segs = [(z[1].split('+'), int(z[2])) for z in items]
    if side == 'lower': rows = rows[::-1]; segs = segs[::-1]     # rows must increase in the stochastic order
    d = os.path.join(HERE, 'cert', name); os.makedirs(d, exist_ok=True); wd = '%s/cert/%s' % (WH, name)
    if os.environ.get('REB'):      # rebalance: shift the rows of the last run by the measured slack of each segment, keeping the reserve REB in total
        old = [list(map(int, l.split())) for l in open(os.path.join(d, 'path.txt')).read().split('\n')[1:] if l]; M = len(old)-1; res = float(os.environ['REB'])/M; sl = []
        for i in range(M):
            t = wsl('head -n 1 ~/percA/cert/%s/f.%d.txt' % (name, i)).stdout; z = float(re.search(r'slack (\S+)', t).group(1)); z = z if 'uniform' in t else z/6 if z > 0 else z/3; sl.append(z)
        k0 = k1 = -1
        if os.environ.get('KEEP') == 'auto':      # the feasible segments next to the solved end keep their rows (and their certificates)
            z = [i for i in range(M) if sl[i] <= -1e-7]; k0, k1 = ((z[-1]+1 if z else 0), M-1) if side == 'lower' else (0, (z[0] if z else M)-1)
        rows = [r[:] for r in old]; c = 0.0; up = side == 'upper'; mt = __import__('math')
        for i in (range(M) if up else range(M-1, -1, -1)):      # from the solved end to the homogeneous end; auxiliary types keep their (finally zero) weight
            k = i+1 if up else i
            if os.environ.get('FIX'):    # repair: smallest whole carry in grid units that makes every segment feasible
                c = 0 if c == 0 and sl[i] > -1e-7 else max(0, mt.ceil(c+0.05-sl[i]*D)); rows[k] = [x-sg*c if Lm[q] else x for q, x in enumerate(old[k])]
            else:
                c += sg*((res if k0 <= i <= k1 else sl[i])-res); rows[k] = [x+(mt.floor(c*D) if Lm[q] else 0) for q, x in enumerate(old[k])]
        rows = [[max(0, x) for x in r] for r in rows]; pf = rows[0 if side == 'lower' else -1][0]/D; print('slacks', ['%.2e' % z for z in sl])
    if os.environ.get('RESUME'): rows = [list(map(int, l.split())) for l in open(os.path.join(d, 'path.txt')).read().split('\n')[1:] if l]; pf = rows[0 if side == 'lower' else -1][0]/D
    pt_new = '%d %d %d\n' % (D, len(types), len(rows)-1)+''.join(' '.join(map(str, r))+'\n' for r in rows); pf_ = os.path.join(d, 'path.txt')
    # checkpoint: a finished segment is kept when both of its rows are unchanged
    ow = open(pf_).read().split('\n') if os.path.exists(pf_) else []; nw = pt_new.split('\n'); keep = [q for q in range(len(rows)-1) if len(ow) == len(nw) and ow[0] == nw[0] and ow[q+1:q+3] == nw[q+1:q+3]]; same = True
    drop = [q for q in range(400) if q not in keep]
    if ow != nw: [wsl('cd ~/percA/cert/%s 2>/dev/null && rm -f %s' % (name, ' '.join('f.%d.*' % q for q in drop[z:z+100]))) for z in range(0, len(drop), 100)]
    open(os.path.join(d, 'path.txt'), 'w', newline='\n').write('%d %d %d\n' % (D, len(types), len(rows)-1)+''.join(' '.join(map(str, r))+'\n' for r in rows))
    print('t0 %.4f' % t0); print('p float %.6f -> certify %.5f' % (p, pf)); [print('  ', i, r) for i, r in enumerate(rows)]; sys.stdout.flush()
    # consecutive segments with the same patches and m go to one process, cut into about `jobs` chunks
    only = os.environ.get('ONLY'); todo = [int(x) for x in only.split(',')] if only else list(range(len(segs))); fin = wsl('cd ~/percA/cert/%s 2>/dev/null && grep -l "^ok" f.*.txt' % name).stdout.split() if same else []; todo = [i for i in todo if 'f.%d.txt' % i not in fin]; print('todo', todo, flush=True); size = max(1, -(-len(todo)//jobs)); ch = []
    for i in todo:
        if ch and ch[-1][-1] == i-1 and segs[i] == segs[i-1] and len(ch[-1]) < size: ch[-1].append(i)
        else: ch.append([i])
    def run(c):
        pt, m = segs[c[0]]; t0 = time.time()
        r = wsl('mkdir -p ~/percA/cert/%s; cd ~/percA; cp subst2 subst2_%s_%d; nice -n 10 ./subst2_%s_%d %s cert %s/path.txt %d-%d %d cert/%s/f_%s 1e-3 2>&1 | grep -v states' % (name, name, c[0], name, c[0], ','.join(pt), wd, c[0] if side == 'upper' else c[-1], c[-1] if side == 'upper' else c[0], m, name, pt[0]))
        print(c, pt, m, r.stdout.strip()[-900:], '%.0fs' % (time.time()-t0), flush=True)
    if not os.environ.get('COLLECT'):
        with ThreadPoolExecutor(jobs) as ex: list(ex.map(run, ch))
    S = []; pats = {}
    for i, (pt, m) in enumerate(segs):
        t = wsl('cat ~/percA/cert/%s/f.%d.txt' % (name, i)).stdout; L = re.findall(r'region (\S+) ncf (\d+) eta (\S+) delta((?: -?\d+)+)', t)
        if 'ok 1' not in t: print('segment', i, 'MISSING or failed'); continue
        S.append(dict(seg=i, patches=[dict(name=q, m=int(a[1])-1, delta=[int(x) for x in a[3].split()], flow='f.%d.%d.%%d.bin' % (i, j)) for j, (q, a) in enumerate(zip(pt, L))]))
        for q in pt: pats[q] = json.load(open(os.path.join(HERE, 'reg', q+'.json')))
    json.dump(dict(lattice=lat, side=side, D=D, U=10**7, p='%d/%d' % (round(pf*D), D), types=types, path=rows, segments=S, patches=pats), open(os.path.join(d, 'cert.json'), 'w'))
    wsl('cp %s/cert.json ~/percA/cert/%s/' % (wd, name)); print('written', len(S), 'of', len(segs)); sys.exit(len(S) != len(segs))
if __name__ == '__main__': main()
