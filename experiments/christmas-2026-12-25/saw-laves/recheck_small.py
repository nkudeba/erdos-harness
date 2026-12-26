"""Run check_small.py on every certificate in certs/, a few at a time; print one line each. usage: python recheck_small.py [processes]"""
import glob, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__))

def one(c):
    n = os.path.basename(c)[:-5]
    a = [sys.executable, os.path.join(here, 'check_small.py'), c, os.path.join(here, 'lattices', n.split('-')[0]+'.txt'), n.split('-')[0]]
    r = subprocess.run(a+(['plain'] if n.endswith('plain') else []), capture_output=True, text=True)
    t = (r.stdout.strip().splitlines() or r.stderr.strip().splitlines() or ['no output'])[-1]
    print('%-32s %s' % (n, t), flush=True)
    return r.returncode

if __name__ == '__main__':
    cs = sorted(glob.glob(os.path.join(here, 'certs', '*.cert')), key=os.path.getsize)
    with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 1) as ex:
        bad = sum(x != 0 for x in ex.map(one, cs))
    print(len(cs), 'certificates,', bad, 'rejected')
