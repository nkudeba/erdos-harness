"""Second, slow, checker in plain Python. It builds each Laves lattice from its own description (not from the table), finds an
isomorphism with the table named in the certificate, decodes the states, and checks M x <= lambda x with exact fractions.
Walks are identified by their turning numbers, not by the code used in the certificate.

  python check_small.py cert table name [plain]    check a certificate (up to a few 100,000 states); plain as in check_cw.cpp
  python check_small.py --accept table name n cert  follow every doubly extendable n-step walk through the automaton: none may
                                                    ever be refused
  python check_small.py --corrupt cert out          write a damaged copy of a certificate
"""
import math, struct, sys
from fractions import Fraction
from functools import lru_cache
if not __debug__: raise SystemExit("refused: python -O would switch off the asserts that decide here")

H3 = math.sqrt(3)/2

def lattice(name):
    """basis a, b; list of vertex positions in one cell; edges as pairs of positions (one per translation class)"""
    hexb = ((1.0, 0.0), (0.5, H3))
    P = lambda b, x, y: (x*b[0][0]+y*b[1][0], x*b[0][1]+y*b[1][1])
    if name == 'D33434':            # points of Z^2; every unit square holds a short edge, horizontal and vertical in a checkerboard
        b = ((1.0, 1.0), (1.0, -1.0))
        V = [(0, 0), (1, 0), (.3, .5), (.7, .5), (1.5, .3), (1.5, .7)]
        E = [((.3, .5), (.7, .5)), ((1.5, .3), (1.5, .7)), ((.3, .5), (0, 0)), ((.3, .5), (0, 1)), ((.7, .5), (1, 0)), ((.7, .5), (1, 1)),
             ((1.5, .3), (1, 0)), ((1.5, .3), (2, 0)), ((1.5, .7), (1, 1)), ((1.5, .7), (2, 1))]
    elif name == 'D33344':          # rows of hubs joined in line, zigzag chains between the rows
        b = ((1.0, 0.0), (0.5, 1.2))
        V = [(0, 0), (0, .5), (.5, .7)]
        E = [((0, 0), (1, 0)), ((0, 0), (0, .5)), ((0, .5), (.5, .7)), ((.5, .7), (1, .5)), ((.5, .7), (.5, 1.2))]
    elif name == 'D33336':          # triangles of the triangular lattice; the six round every seventh point are merged into a hub
        hub = lambda x, y: (x+3*y) % 7 == 0
        tri = lambda x, y, up: [(x, y), (x+1, y), (x, y+1)] if up else [(x+1, y), (x, y+1), (x+1, y+1)]
        def rep(t):
            h = [p for p in t if hub(*p)]
            q = h or t
            z = [P(hexb, *p) for p in q]
            return (sum(p[0] for p in z)/len(z), sum(p[1] for p in z)/len(z))
        b = (P(hexb, 7, 0), P(hexb, -3, 1))
        V, E = [], []
        for x in range(0, 7):
            for up in (True, False):
                V.append(rep(tri(x, 0, up)))
            t = tri(x, 0, True)
            for s in (tri(x, 0, False), tri(x-1, 0, False), tri(x, -1, False)):
                common = [p for p in t if p in s]
                assert len(common) == 2
                if not any(hub(*p) for p in common):
                    E.append((rep(t), rep(s)))
    elif name in ('D3464', 'Dkagome', 'D4612', 'D31212'):
        b = hexb
        O, A, B, AB = (0, 0), P(b, 1, 0), P(b, 0, 1), P(b, 1, 1)
        U, D = P(b, 1/3, 1/3), P(b, 2/3, 2/3)
        ma, mb, mc = P(b, .5, 0), P(b, 0, .5), P(b, .5, .5)
        cen = [(U, O), (U, A), (U, B), (D, A), (D, B), (D, AB)]
        mid = [(ma, O), (ma, A), (mb, O), (mb, B), (mc, A), (mc, B)]
        cm = [(U, ma), (U, mb), (U, mc), (D, mc), (D, P(b, .5, 1)), (D, P(b, 1, .5))]
        if name == 'Dkagome':
            V, E = [O, U, D], cen
        elif name == 'D31212':
            V, E = [O, U, D], cen+[(O, A), (O, B), (A, B)]
        elif name == 'D3464':
            V, E = [O, U, D, ma, mb, mc], mid+cm
        else:
            V, E = [O, U, D, ma, mb, mc], cen+mid+cm
    elif name == 'D488':
        b = ((1.0, 0.0), (0.0, 1.0))
        V, E = [(0, 0), (.5, .5)], [((0, 0), (1, 0)), ((0, 0), (0, 1))]+[((.5, .5), (x, y)) for x in (0, 1) for y in (0, 1)]
    elif name == 'square':
        b, V, E = ((1.0, 0.0), (0.0, 1.0)), [(0, 0)], [((0, 0), (1, 0)), ((0, 0), (0, 1))]
    elif name == 'honeycomb':
        b, V = hexb, [P(hexb, 1/3, 1/3), P(hexb, 2/3, 2/3)]
        E = [(V[0], V[1]), (V[0], P(hexb, -1/3, 2/3)), (V[0], P(hexb, 2/3, -1/3))]
    else:
        raise SystemExit('unknown lattice')
    det = b[0][0]*b[1][1]-b[0][1]*b[1][0]
    cls = []
    def loc(p):
        for c, q in enumerate(cls):
            dx, dy = p[0]-q[0], p[1]-q[1]
            u, v = (dx*b[1][1]-dy*b[1][0])/det, (b[0][0]*dy-b[0][1]*dx)/det
            if abs(u-round(u)) < 1e-6 and abs(v-round(v)) < 1e-6:
                return c, round(u), round(v)
    for p in V:
        if loc(p) is None:
            cls.append(p)
    nb = [[] for _ in cls]
    for p, q in E:
        for p1, q1 in ((p, q), (q, p)):
            c, x, y = loc(p1)
            d, X, Y = loc(q1)
            t = (math.atan2(q1[1]-p1[1], q1[0]-p1[0]), (d, X-x, Y-y))
            if t[1] not in [e for _, e in nb[c]]:
                nb[c].append(t)
    return [[e for _, e in sorted(l)] for l in nb]

def table(fn):
    t = list(map(int, open(fn).read().split()))
    n, k, nb = t[0], 1, []
    for _ in range(n):
        d = t[k]
        nb.append([tuple(t[k+1+3*i:k+4+3*i]) for i in range(d)])
        k += 1+3*d
    return nb

def back(nb):
    return [[nb[d].index((c, -x, -y)) for d, x, y in nb[c]] for c in range(len(nb))]

def maps(A, B, sgn):
    """isomorphisms A -> B of the rotation systems on the quotients: lists of (class, shift)"""
    ra, rb, out = back(A), back(B), []
    for c1 in range(len(B)):
        for s0 in range(len(B[c1])):
            if len(B[c1]) != len(A[0]):
                continue
            M, q, ok = {0: (c1, s0)}, [0], True
            while q and ok:
                c = q.pop()
                d, s = M[c]
                for i in range(len(A[c])):
                    j = (s+sgn*i) % len(B[d])
                    e, f = A[c][i][0], B[d][j][0]
                    if len(A[e]) != len(B[f]):
                        ok = False
                        break
                    img = (f, (rb[d][j]-sgn*ra[c][i]) % len(B[f]))
                    if e not in M:
                        M[e] = img
                        q.append(e)
                    elif M[e] != img:
                        ok = False
                        break
            if ok:
                out.append([M[c] for c in range(len(A))])
    return out

class Lat:
    plain = False
    def __init__(s, name):
        s.nb = lattice(name)
        s.bk = back(s.nb)
        s.deg = [len(l) for l in s.nb]
        rot, ref = maps(s.nb, s.nb, 1), maps(s.nb, s.nb, -1)
        s.order = len(rot)+len(ref)
        dart = lambda M, sg, c, i: (M[c][0], (M[c][1]+sg*i) % s.deg[c])
        s.orb, s.mir = {}, {}
        for c in range(len(s.nb)):
            for i in range(s.deg[c]):
                s.orb[c, i] = min(dart(M, 1, c, i) for M in rot)
                s.mir[c, i] = min((dart(M, -1, c, i) for M in ref), default=None)
    def step(s, v, i):
        d, x, y = s.nb[v[0]][i]
        return (d, v[1]+x, v[2]+y)
    def nbrs(s, v):
        return [(d, v[1]+x, v[2]+y) for d, x, y in s.nb[v[0]]]
    def dirs(s, w):
        return [s.nbrs(a).index(b) for a, b in zip(w, w[1:])]
    def key(s, w):
        """name of a walk up to symmetry: first dart up to rotations, then the turns; the smaller of the walk and its mirror image"""
        d = s.dirs(w)
        t = tuple((d[k]-s.bk[w[k-1][0]][d[k-1]]) % s.deg[w[k][0]] for k in range(1, len(d)))
        k1 = (s.orb[w[0][0], d[0]], t)
        m = s.mir[w[0][0], d[0]]
        if m is None:
            return k1
        return min(k1, (m, tuple(s.deg[w[k+1][0]]-a for k, a in enumerate(t))))
    def escapes(s, v, blocked):
        """infinite path from v that avoids the blocked vertices"""
        if s.plain:
            return True
        xs, ys = [p[1] for p in blocked], [p[2] for p in blocked]
        x0, x1, y0, y1 = min(xs)-2, max(xs)+2, min(ys)-2, max(ys)+2
        seen, st = set(), [v]
        while st:
            p = st.pop()
            if not (x0 <= p[1] <= x1 and y0 <= p[2] <= y1):
                return True
            new = [q for q in s.nbrs(p) if q not in blocked and q not in seen]
            seen.update(new)
            new.sort(key=lambda q: max(abs(2*q[1]-x0-x1), abs(2*q[2]-y0-y1)))
            st += new
        return False
    def candidates(s, W):
        """walks from W[0] to W[-1] made of vertices that the past before W[0] and the future after W[-1] both avoid"""
        pos = {v: k for k, v in enumerate(W)}
        m = len(W)-1
        cut = []
        for i, a in enumerate(W):
            for u in s.nbrs(a):
                if u in pos:
                    if pos[u] > i+1:
                        cut.append((i, pos[u], ()))
                    continue
                if s.plain:
                    continue
                N = s.nbrs(u)
                if sum(z not in pos for z in N) <= 1 and W[0] not in N and W[m] not in N:
                    cut += [(i, pos[z], (u,)) for z in N if pos.get(z, -1) > i+2]
        yield W
        for i, j, u in cut:
            yield W[:i+1]+u+W[j:]
            for i2, j2, u2 in cut:
                if j2 <= i and u2 != u:
                    yield W[:i2+1]+u2+W[j2:i+1]+u+W[j:]
                elif j2 <= i and not u:
                    yield W[:i2+1]+u2+W[j2:i+1]+u+W[j:]

class Cert:
    def __init__(s, fn, tab, name):
        s.L = Lat(name)
        T = table(tab)
        iso = [(sg, M) for sg in (1, -1) for M in maps(T, s.L.nb, sg)]
        assert iso and len(T) == len(s.L.nb), 'the table is not this lattice'
        sg, M = iso[0]
        rt = back(T)
        with open(fn, 'rb') as f:
            head = f.readline().split()
            s.lam = Fraction(int(head[2]), int(head[4]))
            n = int(head[6])
            data = f.read()
        assert len(data) == 12*n
        rep = [min(m[c][0] for sg2 in (1, -1) for m in maps(T, T, sg2)) for c in range(len(T))]
        @lru_cache(None)
        def cnt(r, c, b):
            return 1 if r == 0 else sum(cnt(r-1, T[c][i][0], rt[c][i]) for i in range(len(T[c])) if i != b)
        off, o = [], 0
        for l in range(48):
            for c in range(len(T)):
                if rep[c] == c:
                    off.append((o, l, c))
                    o += cnt(l, c, -1)
        s.x, s.walks, h = {}, [], 0
        for code, val in struct.iter_unpack('<Qf', data):
            while h+1 < len(off) and off[h+1][0] <= code:
                h += 1
            r, l, c = code-off[h][0], off[h][1], off[h][2]
            b, w = -1, [(M[c][0], 0, 0)]
            for k in range(l):
                for i in range(len(T[c])):
                    if i == b:
                        continue
                    z = cnt(l-k-1, T[c][i][0], rt[c][i])
                    if r < z:
                        break
                    r -= z
                d = w[-1][0]
                w.append(s.L.step(w[-1], (M[c][1]+sg*i) % s.L.deg[d]))
                c, b = T[c][i][0], rt[c][i]
            w = tuple(w)
            assert val > 0 and len(set(w)) == len(w)
            kk = s.L.key(w)
            assert kk not in s.x, 'state stored twice'
            s.x[kk] = Fraction(val)
            s.walks.append(w)
        s.lo, s.hi = min(len(w) for w in s.walks), max(len(w) for w in s.walks)
    def best(s, W):
        """(least value, state) for the walk W, None if W is refused"""
        B = set(W)
        if not s.L.escapes(W[-1], B) or not s.L.escapes(W[0], B):
            return None
        k = s.L.key(W)
        if k in s.x:
            return s.x[k], W
        out = []
        for S in s.L.candidates(W):
            if len(set(S)) < len(S):
                continue
            for a in range(max(0, len(S)-s.hi), len(S)-s.lo+1):
                k = s.L.key(S[a:])
                if k in s.x:
                    out.append((s.x[k], S[a:]))
                    break
        return min(out)
    def starts(s):
        for c in range(len(s.L.nb)):
            st = [((c, 0, 0),)]
            while st:
                w = st.pop()
                if len(w) == s.lo:
                    yield w
                    continue
                for v in s.L.nbrs(w[-1]):
                    if v not in w:
                        W = w+(v,)
                        if s.L.escapes(v, set(W)) and s.L.escapes(W[0], set(W)):
                            st.append(W)
    def check(s):
        bad = 0
        for w in s.starts():
            assert s.L.key(w) in s.x, 'start walk not stored'
        for w in s.walks:
            t = Fraction(0)
            for v in s.L.nbrs(w[-1]):
                if v not in w:
                    b = s.best(w+(v,))
                    if b:
                        t += b[0]
            bad += t > s.lam*s.x[s.L.key(w)]
        return bad

def doubly(L, w):
    """two disjoint infinite paths from the ends of w that avoid w (augmenting paths, vertex capacities 1)"""
    B = set(w)
    xs, ys = [p[1] for p in w], [p[2] for p in w]
    x0, x1, y0, y1 = min(xs)-2, max(xs)+2, min(ys)-2, max(ys)+2
    out = lambda p: not (x0 <= p[1] <= x1 and y0 <= p[2] <= y1)
    nxt, prv = {}, {}                         # flow
    for src in (w[-1], w[0]):
        # search states (vertex, side): side 'o' = we may leave the vertex freely, 'i' = entered a used vertex from outside
        par, st, end = {(src, 'o'): None}, [(src, 'o')], None
        while st and end is None:
            p, side = st.pop()
            steps = []
            if side == 'o':
                for q in L.nbrs(p):
                    if q in B or nxt.get(p) == q:
                        continue
                    steps.append((q, 'i') if q in prv else (q, 'o'))
            if (side == 'i' or p in prv) and prv.get(p) is not None:      # push back along the flow into p
                q = prv[p]
                steps.append((q, 'o'))
            for z in steps:
                if z in par:
                    continue
                par[z] = (p, side)
                if z[1] == 'o' and out(z[0]) and z[0] not in prv:
                    end = z
                    break
                st.append(z)
        if end is None:
            return False
        path = []
        while end is not None:
            path.append(end)
            end = par[end]
        path.reverse()
        for (p, _), (q, _) in zip(path, path[1:]):
            if prv.get(p) == q:
                del prv[p]
                if nxt.get(q) == p:
                    del nxt[q]
        for (p, a), (q, b) in zip(path, path[1:]):
            if q in L.nbrs(p) and prv.get(p) != q and not (b == 'o' and nxt.get(q) == p):
                nxt[p] = q
                prv[q] = p
    return True

def accept(C, n):
    """depth-first over all n-step walks; every doubly extendable one is followed through the automaton"""
    L, tot, ext = C.L, 0, 0
    for c in range(len(L.nb)):
        st = [(((c, 0, 0),), ((c, 0, 0),))]
        while st:
            w, S = st.pop()
            if len(w) == n+1:
                tot += 1
                if doubly(L, w):
                    ext += 1
                    assert S is not None, ('a doubly extendable walk was refused', w)
                continue
            for v in L.nbrs(w[-1]):
                if v in w:
                    continue
                T = None
                if S is not None and v not in S:
                    W = S+(v,)
                    if len(W) < C.lo:
                        T = W if L.escapes(v, set(W)) and L.escapes(W[0], set(W)) else None
                    else:
                        b = C.best(W)
                        T = b and b[1]
                st.append((w+(v,), T))
    return tot, ext

if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == '--corrupt':
        d = bytearray(open(a[1], 'rb').read())
        h = d.index(b'\n')+1
        n = (len(d)-h)//12
        k = h+12*(n//3)+8
        v = struct.unpack('<f', d[k:k+4])[0]
        d[k:k+4] = struct.pack('<f', v*0.999)
        open(a[2], 'wb').write(d)
        print('value of state', n//3, 'lowered by 0.1%')
    elif a[0] == '--accept':
        C = Cert(a[4], a[1], a[2])
        print(a[2], 'n', a[3], 'walks %d, doubly extendable %d, none refused' % accept(C, int(a[3])))
    else:
        Lat.plain = a[3:] == ['plain']
        C = Cert(*a[:3])
        print(a[2], 'symmetry group', C.L.order, 'states', len(C.walks), 'walk lengths', C.lo-1, 'to', C.hi-1)
        bad = C.check()
        print('REJECTED: %d states violate the inequality' % bad if bad else 'ACCEPTED: mu <= %s = %.7f' % (C.lam, C.lam))
        sys.exit(1 if bad else 0)
