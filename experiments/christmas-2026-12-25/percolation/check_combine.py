"""python -I check_combine.py NAME LOGDIR : the ranges verified for one cert.json (same sha256) must cover every segment."""
import sys, os, re, glob
if not __debug__: raise SystemExit("refused: python -O would switch off the asserts that decide here")
n, d = sys.argv[1:3]; seen = {}
for f in sorted(glob.glob(os.path.join(d, n+'.*-*.txt'))):
    t = open(f).read(); m = re.search(r'VERIFIED segments (\d+)\.\.(\d+) of 0\.\.(\d+) for (\w+) (\w+) p = (\S+) = (\S+)  cert.json sha256 (\w+)', t)
    if not m: print('no verdict in', f, file=sys.stderr); continue
    a, b, M = map(int, m.groups()[:3]); assert all('segment %d ok' % i in t for i in range(a, b+1)); seen.setdefault((M,)+m.groups()[3:], set()).update(range(a, b+1))
for (M, lat, side, p, x, sha), S in seen.items():
    if S == set(range(M+1)): print('CERTIFIED (ranges together cover segments 0..%d) %s %s p = %s = %s  cert.json sha256 %s' % (M, lat, side, p, x, sha))
    else: print(n, 'incomplete', sorted(S), 'of', M, file=sys.stderr)
