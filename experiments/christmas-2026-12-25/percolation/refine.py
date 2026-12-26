"""refine.py CERTDIR SEGFILE... : change the delta unit of cert.json from 1e-7 to 1e-8 and replace the segments recomputed with UNIT=1e8 (sh/fine.sh).
All other deltas are multiplied by 10; their flows stay valid, because coefficient and scale both grow by 10.  check_cert.py decides, not this script."""
import sys, json, re, os
f = os.path.join(sys.argv[1], 'cert.json'); C = json.load(open(f)); assert C['U'] == 10**7; C['U'] = 10**8; new = {}
for g in sys.argv[2:]:
    t = open(g).read(); i = int(re.match(r'seg (\d+)', t).group(1)); L = re.findall(r'region \S+ ncf (\d+) eta \S+ delta((?: -?\d+)+)', t); assert 'ok 1' in t and len(L) == 1
    new[i] = (int(L[0][0])-1, [int(x) for x in L[0][1].split()])
for s in C['segments']:
    if s['seg'] in new: (r,) = s['patches']; m, d = new.pop(s['seg']); assert r['m'] == m and len(d) == len(r['delta']); r['delta'] = d
    else:
        for r in s['patches']: r['delta'] = [10*x for x in r['delta']]
assert not new; json.dump(C, open(f, 'w'))
