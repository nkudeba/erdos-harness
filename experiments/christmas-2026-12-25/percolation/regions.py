"""Lattices as periodic planar graphs, and finite patches written as region files for subst.c.

All lattices live on Z^2 vertices.  Edge types carry the weights.
  ET  (3^3,4^2)   : Z^2 + "/" diagonals in even rows.  H, V (odd rows), S (slanted: vertical and diagonal of even rows), A = diagonal of odd rows (not in L)
  SS  (3^2,4,3,4) : Z^2 + "/" in faces (even,even) + "\" in faces (odd,odd).  s = Z^2 edges, d = diagonals; A = diagonals completing a triangulation (not in L)
  SH  (3^4,6)     : triangular lattice minus the vertices a+3b=0 mod 7.  h hexagon, t triangle-B, m two-fold edges, c = spokes (not in L)
  TR  triangular  : a (Z^2 edges), d diagonal
"""
import math, itertools, sys

def et_edges(x, y):
    e = [((x, y), (x+1, y), 'H'), ((x, y), (x, y+1), 'S' if y % 2 == 0 else 'V')]
    e.append(((x, y), (x+1, y+1), 'S' if y % 2 == 0 else 'A'))
    return e
def ss_edges(x, y, completed=False):
    e = [((x, y), (x+1, y), 's'), ((x, y), (x, y+1), 's')]
    if x % 2 == 0 and y % 2 == 0: e.append(((x, y), (x+1, y+1), 'd'))
    if x % 2 == 1 and y % 2 == 1: e.append(((x+1, y), (x, y+1), 'd'))
    return e
def tr_edges(x, y):
    return [((x, y), (x+1, y), 'a'), ((x, y), (x, y+1), 'a'), ((x, y), (x+1, y+1), 'd')]
def sh_edges(a, b):
    out = []
    cen = lambda p: (p[0]+3*p[1]) % 7 == 0
    N6 = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    def hub(p):
        for d in N6:
            q = (p[0]+d[0], p[1]+d[1])
            if cen(q): return q
    for d, (l, r) in (((1, 0), ((0, 1), (1, -1))), ((0, 1), ((1, 0), (-1, 1))), ((1, -1), ((1, 0), (0, -1)))):
        p = (a, b); q = (a+d[0], b+d[1])
        if cen(p) or cen(q): t = 'c'
        elif hub(p) == hub(q): t = 'h'
        else:
            x = (a+l[0], b+l[1]); y = (a+r[0], b+r[1])
            def isB(z): return not cen(z) and len({hub(p), hub(q), hub(z)}) == 3
            t = 't' if (isB(x) or isB(y)) else 'm'
        out.append((p, q, t))
    return out

def nofilter(f, drop):
    return lambda x, y: [e for e in f(x, y) if e[2] not in drop]
def st_edges(x, y):
    e = ss_edges(x, y)
    if x % 2 == 1 and y % 2 == 0: e.append(((x, y), (x+1, y+1), 'A'))
    if x % 2 == 0 and y % 2 == 1: e.append(((x+1, y), (x, y+1), 'A'))
    return e

N6 = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
def sx_key(p, q):
    ks = []
    for s in (1, -1):
        for a, b in ((p, q), (q, p)): ks.append(((s*(a[0]+3*a[1])) % 7, s*(b[0]-a[0]), s*(b[1]-a[1])))
    return min(ks)
# hexagon chords added to SH: SX three chords, SC one long chord.  Types = orbits under translations and the half-turn about a hexagon centre.
def make_chorded(CH):
    def raw(a, b):
        e = [(p, q, t) for p, q, t in sh_edges(a, b) if t != 'c']
        if (a+3*b) % 7 == 0:
            for i, j in CH: e.append(((a+N6[i][0], b+N6[i][1]), (a+N6[j][0], b+N6[j][1]), 'A'))
        return e
    T = {}; c = {}
    for a in range(7):
        for p, q, t in raw(a, 0): z = sx_key(p, q); T.setdefault(z, t); c[z] = c.get(z, 0)+1
    ks = sorted(T, key=lambda z: (T[z] == 'A', T[z], z)); cnt = {}; names = {}; n = []
    for z in ks: t = T[z]; cnt[t] = cnt.get(t, 0)+1; names[z] = t+str(cnt[t]); n.append(c[z])
    ty = [names[z] for z in ks]
    return dict(f=lambda a, b: [(p, q, names[sx_key(p, q)]) for p, q, t in raw(a, b)], types=ty, n=n, L=[0 if t[0] == 'A' else 1 for t in ty], pos=lambda v: (v[0]+0.5*v[1], v[1]*math.sqrt(3)/2))

LAT = {
 'SX': make_chorded(((0, 2), (3, 5), (2, 5))), 'SC': make_chorded(((2, 5),)),
 'ET': dict(f=et_edges, types=['H', 'V', 'S', 'A'], n=[2, 1, 2, 1], L=[1, 1, 1, 0], pos=lambda v: (v[0]-0.5*v[1], v[1]*0.9)),
 'SS': dict(f=ss_edges, types=['s', 'd'], n=[8, 2], L=[1, 1], pos=lambda v: (v[0], v[1])),
 'SH': dict(f=sh_edges, types=['h', 't', 'm', 'c'], n=[6, 6, 3, 6], L=[1, 1, 1, 0], pos=lambda v: (v[0]+0.5*v[1], v[1]*math.sqrt(3)/2)),
 'EV': dict(f=lambda x, y: [(p, q, 'D' if (t == 'S' and p[0] != q[0]) else t) for p, q, t in et_edges(x, y) if t != 'A'], types=['H', 'V', 'S', 'D'], n=[2, 1, 1, 1], L=[1, 1, 1, 1], pos=lambda v: (v[0]-0.5*v[1], v[1]*0.9)),
 'EU': dict(f=nofilter(et_edges, 'A'), types=['H', 'V', 'S'], n=[2, 1, 2], L=[1, 1, 1], pos=lambda v: (v[0]-0.5*v[1], v[1]*0.9)),
 'SU': dict(f=nofilter(sh_edges, 'c'), types=['h', 't', 'm'], n=[6, 6, 3], L=[1, 1, 1], pos=lambda v: (v[0]+0.5*v[1], v[1]*math.sqrt(3)/2)),
 'ST': dict(f=st_edges, types=['s', 'd', 'A'], n=[8, 2, 2], L=[1, 1, 0], pos=lambda v: (v[0], v[1])),
 'TQ': dict(f=tr_edges, types=['a', 'd'], n=[2, 1], L=[1, 0], pos=lambda v: (v[0]-0.5*v[1], v[1]*math.sqrt(3)/2)),    # square lattice, reached from the triangular one
 'HC': dict(f=lambda x, y: [((x, y), (x+1, y), 'H'), ((x, y), (x, y+1), 'V' if (x+y) % 2 == 0 else 'X')], types=['H', 'V', 'X'], n=[2, 1, 1], L=[1, 1, 0], pos=lambda v: (v[0], v[1])),   # honeycomb as a brick wall in Z^2
 'TR': dict(f=tr_edges, types=['a', 'd'], n=[2, 1], L=[1, 1], pos=lambda v: (v[0]-0.5*v[1], v[1]*math.sqrt(3)/2)),
}

def graph(name, rad=9):
    f = LAT[name]['f']; adj = {}; E = {}
    for x in range(-rad, rad+1):
        for y in range(-rad, rad+1):
            for p, q, t in f(x, y):
                E[frozenset((p, q))] = t
                adj.setdefault(p, []).append(q); adj.setdefault(q, []).append(p)
    return adj, E

def count_types(name):
    """edges per 14x14 torus block / 196 -> per vertex counts, a check of n"""
    f = LAT[name]['f']; c = {}
    for x in range(14):
        for y in range(14):
            for _, _, t in f(x, y): c[t] = c.get(t, 0)+1
    return c

def region(name, interior, extra=()):
    """interior vertices + all their neighbours as terminals (+ extra terminals); every edge among them inside the outer cycle"""
    adj, E = graph(name); pos = LAT[name]['pos']
    I = set(interior); V = set(I) | set(extra)
    for v in I: V |= set(adj[v])
    I = {v for v in V if all(u in V for u in adj[v])}
    T = V - I
    ed = [(tuple(sorted(e)), t) for e, t in E.items() if set(e) <= V]
    # outer face walk
    nb = {v: sorted((u for u in adj[v] if u in V), key=lambda u: math.atan2(pos(u)[1]-pos(v)[1], pos(u)[0]-pos(v)[0])) for v in V}
    s = min(V, key=lambda v: pos(v)); walk = [s]
    # start: previous direction pointing left (outside)
    def nxt(prev_angle, v):
        # first neighbour clockwise-after the reversed incoming direction -> keep the outer face on the right
        best = None
        for u in nb[v]:
            a = math.atan2(pos(u)[1]-pos(v)[1], pos(u)[0]-pos(v)[0])
            d = (a - prev_angle) % (2*math.pi)
            if d < 1e-9: d = 2*math.pi
            if best is None or d < best[0]: best = (d, u, a)
        return best[1], best[2]
    ang = math.pi; v = s; first = None
    while True:
        u, a = nxt(ang, v)
        if first is None: first = (v, u)
        elif (v, u) == first: break
        walk.append(u); ang = (a+math.pi) % (2*math.pi); v = u
        if len(walk) > 500: raise RuntimeError('walk')
    cyc = walk[:-1]
    cyc = [v for i, v in enumerate(cyc) if v not in cyc[:i]]   # a repeated (cut) vertex: any one of its positions is valid
    term = [v for v in cyc if v in T]
    if set(term) != T: raise ValueError('terminal not on the outer face')
    return dict(lat=name, term=term, inter=sorted(I), edges=ed)

def autos(R):
    """dihedral maps of the terminals that extend to type-preserving automorphisms; returns list of vertex maps"""
    T = R['term']; k = len(T); I = R['inter']
    E = {frozenset(e): t for e, t in R['edges']}
    nbr = {}
    for e, t in E.items():
        a, b = tuple(e); nbr.setdefault(a, {})[b] = t; nbr.setdefault(b, {})[a] = t
    out = []
    for refl in (0, 1):
        for s in range(k):
            m = {T[i]: T[(s-i) % k if refl else (s+i) % k] for i in range(k)}
            if any(nbr[m[a]].get(m[b]) != t for a in T for b, t in nbr[a].items() if b in m): continue
            sols = []
            def ext(j, m, used):
                if sols: return
                if j == len(I): sols.append(dict(m)); return
                v = I[j]
                for u in I:
                    if u in used or len(nbr[u]) != len(nbr[v]): continue
                    if all(nbr[u].get(m[b]) == t for b, t in nbr[v].items() if b in m):
                        m[v] = u; ext(j+1, m, used | {u}); del m[v]
            ext(0, m, frozenset())
            if sols: out.append(sols[0])
    return out

def order_edges(R):
    pos = LAT[R['lat']]['pos']; V = R['term']+R['inter']; T = set(R['term'])
    best = None
    for i in range(24):
        th = math.pi*i/12+0.013
        o = sorted(V, key=lambda v: pos(v)[0]*math.cos(th)+pos(v)[1]*math.sin(th)); rk = {v: j for j, v in enumerate(o)}
        ed = sorted(R['edges'], key=lambda et: (max(rk[et[0][0]], rk[et[0][1]]), min(rk[et[0][0]], rk[et[0][1]])))
        last = {}
        for j, (e, t) in enumerate(ed):
            for v in e: last[v] = j
        act = set(); cost = 0; peak = 0
        for j, (e, t) in enumerate(ed):
            act |= set(e); peak = max(peak, len(act)); cost += 3.6**len(act)
            act -= {v for v in e if last[v] == j and v not in T}
        if best is None or cost < best[0]: best = (cost, peak, ed)
    return best[2], best[1]

def write(R, path):
    ed, peak = order_edges(R); T = R['term']; V = T+R['inter']; ix = {v: i for i, v in enumerate(V)}
    au = autos(R); ty = LAT[R['lat']]['types']
    eidx = {frozenset(e): i for i, (e, t) in enumerate(ed)}
    orb = [-1]*len(ed); no = 0
    for i, (e, t) in enumerate(ed):
        if orb[i] < 0:
            for m in au: orb[eidx[frozenset(m[v] for v in e)]] = no
            no += 1
    with open(path, 'w', newline='\n') as f:
        f.write('%s %d %d %d %d %d %d\n' % (R['lat'], len(V), len(T), len(ed), no, len(ty), len(au)))
        f.write(' '.join(map(str, LAT[R['lat']]['n']))+'\n'+' '.join(map(str, LAT[R['lat']]['L']))+'\n')
        for i, (e, t) in enumerate(ed): f.write('%d %d %d %d\n' % (ix[e[0]], ix[e[1]], ty.index(t), orb[i]))
        for m in au: f.write(' '.join(str(ix[m[v]]) for v in T)+'\n')
        f.write('# '+' '.join('%d,%d' % v for v in V)+'\n')
    import json
    with open(path.replace('.reg', '.json'), 'w', newline='\n') as f:
        json.dump(dict(terminals=T, interior=R['inter'], edges=[[e[0], e[1], orb[i]] for i, (e, t) in enumerate(ed)], symmetries=[[ix[m[v]] for v in V] for m in au]), f)
    return dict(k=len(T), I=len(R['inter']), e=len(ed), orb=no, aut=len(au), peak=peak)

REG = {
 'TQ_a': ('TQ', [(0, 0), (1, 0)]),
 'TQ_c': ('TQ', [(0, 0), (1, 0), (0, 1), (1, 1)]), 'HC_6': ('HC', [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)]), 'HC_4': ('HC', [(0, 0), (1, 0), (0, 1), (1, 1)]),
 'TR_h': ('TR', [(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (-1, -1)]),
 'SU_18': ('SU', [(-2, 0), (-2, 1), (-2, 2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (0, -2), (0, -1), (0, 1), (0, 2), (1, -2), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0)]),
 'SU_6t': ('SU', [(0, 1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1)]), 'SU_8': ('SU', [(-1, 1), (-1, 2), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1)]),
 'SH_3': ('SH', [(1, 0), (1, 1), (2, 0)]), 'SH_4a': ('SH', [(0, 1), (0, 2), (1, 0), (1, 1)]), 'SH_4b': ('SH', [(1, -1), (1, 0), (2, -1), (2, 0)]), 'SH_4c': ('SH', [(1, 1), (2, 0), (2, 1), (3, 0)]),
 'SC_4': ('SC', [(0, 1), (0, 2), (1, 0), (1, 1)]), 'SC_4b': ('SC', [(1, 0), (1, 1), (2, -2), (2, -1)]), 'SC_2': ('SC', [(1, 0), (2, -1)]), 'SC_8': ('SC', [(0, 1), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0), (3, -2)]),
 'SC_12': ('SC', [(-2, 1), (-2, 2), (-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1)]),
 'SS_12': ('SS', [(-3, 0), (-3, 1), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (0, 0), (0, 1)]),
 'EU_10': ('EU', [(-2, -2), (-2, -1), (-2, 0), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1)]),
 'EU_10b': ('EU', [(-3, -2), (-3, -1), (-2, -2), (-2, -1), (-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, 0), (0, 1)]),
 'SX_2': ('SX', [(3, 0), (4, 0)]), 'SX_4': ('SX', [(0, 1), (0, 2), (1, 0), (1, 1)]), 'SX_6': ('SX', [(0, 1), (1, 0), (1, 1), (2, -2), (2, -1), (3, -2)]),
 'SX_10': ('SX', [(-3, 2), (-3, 3), (-2, 1), (-2, 2), (-1, 1), (-1, 2), (0, 1), (0, 2), (1, 0), (1, 1)]),
 'SS_4': ('SS', [(-1, 0), (-1, 1), (0, 0), (0, 1)]), 'SS_7': ('SS', [(-2, -1), (-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, 0), (0, 1)]),
 'SS_8': ('SS', [(-2, -1), (-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1)]), 'SS_5': ('SS', [(-2, 0), (-1, 0), (-1, 1), (0, 0), (0, 1)]),
 'SU_3': ('SU', [(1, 0), (1, 1), (2, 0)]), 'SU_2': ('SU', [(1, 0), (2, -1)]), 'SU_4': ('SU', [(0, 1), (1, 0), (1, 1), (2, 0)]),
 'SU_4b': ('SU', [(1, -1), (1, 0), (2, -2), (2, -1)]), 'SU_4c': ('SU', [(1, 0), (1, 1), (2, -1), (2, 0)]), 'SU_4d': ('SU', [(1, 0), (1, 1), (2, 0), (2, 1)]),
 'SU_6a': ('SU', [(-1, 2), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)]), 'SU_6b': ('SU', [(1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0)]), 'SU_6c': ('SU', [(1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)]),
 'EU_5a': ('EU', [(-2, 0), (-2, 1), (-1, 0), (-1, 1), (0, 1)]), 'EU_5b': ('EU', [(-2, 0), (-1, 0), (-1, 1), (0, 0), (0, 1)]),
 'EU_6a': ('EU', [(-2, 0), (-2, 1), (-1, 0), (-1, 1), (-1, 2), (0, 1)]), 'EU_6b': ('EU', [(-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, 0), (0, 1)]),
 'EV_r': ('EV', [(0, 0), (1, 0), (1, 1), (2, 1)]), 'EV_t': ('EV', [(0, 0), (0, 1), (1, 1)]), 'EV_a': ('EV', [(0, 0), (1, 1)]), 'EV_g': ('EV', [(0, 1), (1, 1)]), 'EV_s': ('EV', [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (1, 3)]),
 'EU_0': ('EU', [(0, 1)]), 'EU_a': ('EU', [(0, 0), (1, 1)]), 'EU_g': ('EU', [(0, 1), (1, 1)]), 'EU_b': ('EU', [(0, 1), (0, 2)]), 'EU_t': ('EU', [(0, 0), (0, 1), (1, 1)]),
 'EU_q': ('EU', [(0, 1), (1, 1), (0, 2), (1, 2)]), 'EU_r': ('EU', [(0, 0), (1, 0), (1, 1), (2, 1)]), 'EU_s': ('EU', [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (1, 3)]),
 'EU_c': ('EU', [(0, 0), (1, 1), (1, 2)]), 'EU_u': ('EU', [(0, 0), (1, 1), (0, 1), (0, 2)]), 'EU_3': ('EU', [(0, 1), (1, 1), (2, 1)]),
 'EU_v': ('EU', [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2)]),
 'SU_0': ('SU', [(1, 0)]), 'SU_t': ('SU', [(1, 0), (0, 1), (1, 1)]),
 'ST_0': ('ST', [(0, 0)]), 'ST_a': ('ST', [(0, 0), (1, 1)]), 'ST_b': ('ST', [(0, 0), (1, 1), (0, 1), (1, 0)]),

 # ET: interior sets
 'ET_a': ('ET', [(0, 0), (0, 1), (1, 1)]), 'ET_b': ('ET', [(0, 1), (0, 2)]), 'ET_c': ('ET', [(0, 0), (0, 1), (0, 2), (1, 1)]),
 'ET_d': ('ET', [(0, 1), (1, 1), (0, 2), (1, 2)]), 'ET_e': ('ET', [(0, 0), (1, 1), (0, 1), (0, 2), (1, 2)]),
 'ET_f': ('ET', [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (1, 3)]), 'ET_0': ('ET', [(0, 1)]), 'ET_g': ('ET', [(0, 1), (1, 1)]),
 'ET_h': ('ET', [(0, 0), (1, 1)]),
 # SS
 'SS_a': ('SS', [(0, 0), (1, 1)]), 'SS_b': ('SS', [(0, 0), (1, 1), (0, 1), (1, 0)]), 'SS_0': ('SS', [(0, 0)]),
 'SS_c': ('SS', [(0, 0), (1, 1), (0, 1)]), 'SS_d': ('SS', [(0, 0), (1, 1), (0, 1), (1, 0), (1, 2)]), 'SS_e': ('SS', [(0, 0), (1, 1), (0, 1), (1, 0), (1, 2), (2, 1)]),
 'SS_f': ('SS', [(0, 0), (1, 1), (0, 1), (1, 0), (1, 2), (0, -1)]), 'SS_g': ('SS', [(1, 1), (0, 1), (1, 0), (1, 2), (2, 1)]),
 # SH
 'SH_a': ('SH', [(0, 0)]), 'SH_b': ('SH', [(0, 0), (1, 0)]), 'SH_c': ('SH', [(0, 0), (1, 0), (0, 1)]),
 'SH_d': ('SH', [(0, 0), (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]),
 'SH_e': ('SH', [(0, 0), (1, 0), (-1, 0)]), 'SH_f': ('SH', [(0, 0), (1, 0), (-1, 1), (0, -1)]),
 # TR
 'TR_0': ('TR', [(0, 0)]), 'TR_a': ('TR', [(0, 0), (1, 1)]), 'TR_b': ('TR', [(0, 0), (1, 1), (1, 0)]), 'TR_c': ('TR', [(0, 0), (1, 1), (0, 1), (1, 0)]),
}
if __name__ == '__main__':
    import os
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    for n in LAT: print(n, LAT[n]['n'], count_types(n))
    for nm, (lat, I) in REG.items():
        try: print(nm, write(region(lat, I), os.path.join(out, nm+'.reg')))
        except Exception as ex: print(nm, 'ERR', ex)
