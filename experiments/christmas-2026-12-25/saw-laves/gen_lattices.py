"""Build the Archimedean tilings from vertex coordinates (edge length 1), take planar duals to get the Laves lattices,
and write each periodic graph with its point group as a table for laves_saw.c.

Table format (integers, whitespace separated):
  nc                                number of vertex classes modulo translations
  per class: deg, then deg triples (class', dx, dy)   neighbour of (class, 0, 0) is (class', dx, dy)
  ng                                order of the automorphism group modulo translations
  per g, per class c: g(c), then for each neighbour index i of c the index of its image among the neighbours of g(c)
"""
import math, sys, os
from collections import Counter

S3 = math.sqrt(3.0)
EPS = 1e-6

def ring(r, a0, n):
    return [(r*math.cos(math.radians(a0+360.0*j/n)), r*math.sin(math.radians(a0+360.0*j/n))) for j in range(n)]

def rot(v, deg):
    c, s = math.cos(math.radians(deg)), math.sin(math.radians(deg))
    return (c*v[0]-s*v[1], s*v[0]+c*v[1])

def tilings():
    T = {}
    T['square'] = ((1.0, 0.0), (0.0, 1.0), [(0.0, 0.0)])
    T['triangular'] = ((1.0, 0.0), (0.5, S3/2), [(0.0, 0.0)])
    T['honeycomb'] = ((S3, 0.0), rot((S3, 0.0), 60), [(0.0, 0.0), (S3/2, 0.5)])
    T['kagome'] = ((2.0, 0.0), (1.0, S3), [(0.0, 0.0), (1.0, 0.0), (0.5, S3/2)])
    T['33344'] = ((1.0, 0.0), (0.5, 1+S3/2), [(0.0, 0.0), (0.0, 1.0)])
    s = math.sqrt(2+S3)
    T['33434'] = ((s, 0.0), (0.0, s), ring(1/math.sqrt(2), 45+15, 4))
    a = (2.5, S3/2)
    b = rot(a, 60)
    T['33336'] = (a, b, ring(1.0, 0, 6))
    a = (1+S3, 0.0)
    T['3464'] = (a, rot(a, 60), ring(1.0, 30, 6))
    q = 1+math.sqrt(2)
    T['488'] = ((q, 0.0), (0.0, q), ring(1/math.sqrt(2), 0, 4))
    R = (math.sqrt(6)+math.sqrt(2))/2
    a = (3+S3, 0.0)
    T['4612'] = (a, rot(a, 60), ring(R, 15, 12))
    a = (2+S3, 0.0)
    T['31212'] = (a, rot(a, 60), ring(R, 15, 12))
    return T

EXPECT = {'square': '4444', 'triangular': '333333', 'honeycomb': '666', 'kagome': '3366', '33344': '33344', '33434': '33344',
          '33336': '33336', '3464': '3446', '488': '488', '4612': '4 6 12', '31212': '3 12 12'}

class Per:
    """periodic point set with basis a, b"""
    def __init__(s, a, b, pts):
        s.a, s.b = a, b
        s.det = a[0]*b[1]-a[1]*b[0]
        s.pts = []
        for p in pts:
            p = s.red(p)[0]
            if all(s.find(p, [q]) is None for q in s.pts):
                s.pts.append(p)
    def frac(s, p):
        return ((p[0]*s.b[1]-p[1]*s.b[0])/s.det, (s.a[0]*p[1]-s.a[1]*p[0])/s.det)
    def red(s, p):
        u, v = s.frac(p)
        i, j = math.floor(u+EPS), math.floor(v+EPS)
        return (p[0]-i*s.a[0]-j*s.b[0], p[1]-i*s.a[1]-j*s.b[1]), i, j
    def find(s, p, pts=None):
        """(class, i, j) of point p, or None"""
        for c, q in enumerate(s.pts if pts is None else pts):
            u, v = s.frac((p[0]-q[0], p[1]-q[1]))
            if abs(u-round(u)) < 1e-5 and abs(v-round(v)) < 1e-5:
                return c, round(u), round(v)
        return None
    def pos(s, c, i, j):
        q = s.pts[c]
        return (q[0]+i*s.a[0]+j*s.b[0], q[1]+i*s.a[1]+j*s.b[1])

def primal(a, b, pts):
    P = Per(a, b, pts)
    nb = []
    for c in range(len(P.pts)):
        x0, y0 = P.pts[c]
        l = []
        for d in range(len(P.pts)):
            for i in range(-4, 5):
                for j in range(-4, 5):
                    x, y = P.pos(d, i, j)
                    r = math.hypot(x-x0, y-y0)
                    if r > EPS and abs(r-1) < EPS:
                        l.append((math.atan2(y-y0, x-x0), d, i, j))
        l.sort()
        nb.append([(d, i, j) for _, d, i, j in l])
    return P, nb

def dual(P, nb):
    """faces by turning; dual vertex = face centroid; one dual edge per primal edge"""
    def face(c, k):
        # walk around the face to the left of the dart (c,0,0) -> nb[c][k]
        path = []
        cur = (c, 0, 0, k)
        while True:
            path.append(cur)
            c0, i, j, kk = cur
            d, di, dj = nb[c0][kk]
            back = nb[d].index((c0, -di, -dj))
            cur = (d, i+di, j+dj, (back-1) % len(nb[d]))
            if cur == path[0]:
                return path
    cents, sizes = [], []
    D = None
    dart = {}
    pts = []
    for c in range(len(nb)):
        for k in range(len(nb[c])):
            f = face(c, k)
            q = [P.pos(a, i, j) for a, i, j, _ in f]
            pts.append((sum(x for x, _ in q)/len(q), sum(y for _, y in q)/len(q)))
            sizes.append(len(q))
            dart[(c, k)] = len(pts)-1
    D = Per(P.a, P.b, pts)
    deg = [0]*len(D.pts)
    out = [[] for _ in D.pts]
    fsize = [0]*len(D.pts)
    for c in range(len(nb)):
        for k in range(len(nb[c])):
            d, di, dj = nb[c][k]
            back = nb[d].index((c, -di, -dj))
            f1 = D.find(pts[dart[(c, k)]])
            p2 = pts[dart[(d, back)]]
            f2 = D.find((p2[0]+di*P.a[0]+dj*P.b[0], p2[1]+di*P.a[1]+dj*P.b[1]))
            fsize[f1[0]] = sizes[dart[(c, k)]]
            out[f1[0]].append((f2[0], f2[1]-f1[1], f2[2]-f1[2]))
    for c in range(len(out)):
        assert len(set(out[c])) == len(out[c]) == fsize[c], (c, out[c], fsize[c])
        x0, y0 = D.pts[c]
        out[c].sort(key=lambda t: math.atan2(D.pos(*t)[1]-y0, D.pos(*t)[0]-x0))
    # sort classes by decreasing degree so that the walk codes start at hubs
    order = sorted(range(len(out)), key=lambda c: (-len(out[c]), c))
    inv = {c: n for n, c in enumerate(order)}
    D.pts = [D.pts[c] for c in order]
    return D, [[(inv[d], i, j) for d, i, j in out[c]] for c in order]

def group(P, nb):
    """all symmetries of the plane (12- or 8-fold linear parts) that preserve the graph, modulo translations"""
    G = set()
    lin = []
    for k in sorted({30*j for j in range(12)} | {45*j for j in range(8)}):
        for refl in (0, 7.5, 15, 22.5, 30, 45, 60, 75, 90, 105, 120, 135, 150, 165, None):
            c, s = math.cos(math.radians(k)), math.sin(math.radians(k))
            if refl is None:
                lin.append((c, -s, s, c))
            elif k == 0:
                c2, s2 = math.cos(math.radians(2*refl)), math.sin(math.radians(2*refl))
                lin.append((c2, s2, s2, -c2))
    for M in lin:
        f = lambda v: (M[0]*v[0]+M[1]*v[1], M[2]*v[0]+M[3]*v[1])
        ok = True
        for w in (P.a, P.b):
            u, v = P.frac(f(w))
            if abs(u-round(u)) > 1e-5 or abs(v-round(v)) > 1e-5:
                ok = False
        if not ok:
            continue
        p0 = f(P.pts[0])
        for c1 in range(len(nb)):
            t = (P.pts[c1][0]-p0[0], P.pts[c1][1]-p0[1])
            g = lambda v: (f(v)[0]+t[0], f(v)[1]+t[1])
            img, good = [], True
            for c in range(len(nb)):
                h = P.find(g(P.pts[c]))
                if h is None or len(nb[h[0]]) != len(nb[c]):
                    good = False
                    break
                perm = []
                for (d, i, j) in nb[c]:
                    e = P.find(g(P.pos(d, i, j)))
                    if e is None or (e[0], e[1]-h[1], e[2]-h[2]) not in nb[h[0]]:
                        good = False
                        break
                    perm.append(nb[h[0]].index((e[0], e[1]-h[1], e[2]-h[2])))
                if not good:
                    break
                img.append((h[0], tuple(perm)))
            if good:
                G.add(tuple(img))
    return sorted(G)

def write(name, P, nb, outdir):
    G = group(P, nb)
    ident = tuple((c, tuple(range(len(nb[c])))) for c in range(len(nb)))
    G.remove(ident)
    G = [ident]+G
    with open(os.path.join(outdir, name+'.txt'), 'w', newline='\n') as f:
        f.write('%d\n' % len(nb))
        for l in nb:
            f.write('%d  %s\n' % (len(l), '  '.join('%d %d %d' % t for t in l)))
        f.write('%d\n' % len(G))
        for g in G:
            for c, perm in g:
                f.write('%d  %s\n' % (c, ' '.join(map(str, perm))))
    print(name, 'classes', len(nb), 'degrees', dict(Counter(len(l) for l in nb)), 'edges/cell', sum(map(len, nb))//2,
          'group order', len(G))

if __name__ == '__main__':
    outdir = sys.argv[1]
    os.makedirs(outdir, exist_ok=True)
    for name, (a, b, pts) in tilings().items():
        P, nb = primal(a, b, pts)
        assert len({len(l) for l in nb}) == 1, (name, nb)
        write(name, P, nb, outdir)
        D, dnb = dual(P, nb)
        write('D'+name, D, dnb, outdir)
