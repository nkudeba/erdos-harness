#!/usr/bin/env python3
"""Enumerate subgroups of PGL(3,q) (and PGammaL(3,16)) of moderate order and write orbit problems.

usage: groups.py q outdir [maxorder] [seed]

Output:
  outdir/inc.txt          incidence: N, then for each line the q+1 point indices
  outdir/pts.txt          point coordinates (index order)
  outdir/g%05d.txt        one orbit problem per group (see write_problem)
"""
import sys, os, random
from math import gcd

q = int(sys.argv[1]); outdir = sys.argv[2]
MAXORD = int(sys.argv[3]) if len(sys.argv) > 3 else 60
SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 1
BIG = int(sys.argv[5]) if len(sys.argv) > 5 else 1   # sampling multiplier
random.seed(SEED)
os.makedirs(outdir, exist_ok=True)

# ---------------- field ----------------
if q == 16:
    P = 2
    EXP = [0] * 30; LOG = [0] * 16; x = 1
    for i in range(15):
        EXP[i] = x; LOG[x] = i
        x <<= 1
        if x & 16: x ^= 0b10011          # a^4 = a + 1
    for i in range(15, 30): EXP[i] = EXP[i - 15]
    ADD = [[a ^ b for b in range(16)] for a in range(16)]
    MUL = [[0 if a == 0 or b == 0 else EXP[LOG[a] + LOG[b]] for b in range(16)] for a in range(16)]
    NEG = list(range(16))
    FROBPOW = 4      # Frobenius x->x^2 has order 4
else:
    P = q
    ADD = [[(a + b) % q for b in range(q)] for a in range(q)]
    MUL = [[(a * b) % q for b in range(q)] for a in range(q)]
    NEG = [(-a) % q for a in range(q)]
    FROBPOW = 1
INV = [0] * q
for a in range(1, q):
    for b in range(1, q):
        if MUL[a][b] == 1: INV[a] = b
def fpow(a, e):
    r = 1
    for _ in range(e): r = MUL[r][a]
    return r
FROB = [fpow(a, P) for a in range(q)]
def frob_e(a, e):
    for _ in range(e): a = FROB[a]
    return a
SUB = [[ADD[a][NEG[b]] for b in range(q)] for a in range(q)]

# ---------------- geometry ----------------
pts = [(0, 0, 1)] + [(0, 1, b) for b in range(q)] + [(1, a, b) for a in range(q) for b in range(q)]
N = len(pts)
idx = {p: i for i, p in enumerate(pts)}
def norm(v):
    for c in v:
        if c:
            ic = INV[c]
            return (MUL[ic][v[0]], MUL[ic][v[1]], MUL[ic][v[2]])
    raise ValueError("zero vector")
def dot(a, b):
    return ADD[ADD[MUL[a[0]][b[0]]][MUL[a[1]][b[1]]]][MUL[a[2]][b[2]]]
lines = pts  # dual coordinates
pts_on = [[i for i, p in enumerate(pts) if dot(l, p) == 0] for l in lines]
assert all(len(x) == q + 1 for x in pts_on)
lines_thru = [[] for _ in range(N)]
for L, pl in enumerate(pts_on):
    for p in pl: lines_thru[p].append(L)
join = [[-1] * N for _ in range(N)]
for L, pl in enumerate(pts_on):
    for a in pl:
        for b in pl:
            join[a][b] = L

def matvec(M, v):
    return tuple(ADD[ADD[MUL[M[i][0]][v[0]]][MUL[M[i][1]][v[1]]]][MUL[M[i][2]][v[2]]] for i in range(3))
def matmul(A, B):
    return tuple(tuple(ADD[ADD[MUL[A[i][0]][B[0][j]]][MUL[A[i][1]][B[1][j]]]][MUL[A[i][2]][B[2][j]]] for j in range(3)) for i in range(3))
def det(M):
    a = MUL[M[0][0]][SUB[MUL[M[1][1]][M[2][2]]][MUL[M[1][2]][M[2][1]]]]
    b = MUL[M[0][1]][SUB[MUL[M[1][0]][M[2][2]]][MUL[M[1][2]][M[2][0]]]]
    c = MUL[M[0][2]][SUB[MUL[M[1][0]][M[2][1]]][MUL[M[1][1]][M[2][0]]]]
    return ADD[SUB[a][b]][c]
def mfrob(M, e):
    return tuple(tuple(frob_e(M[i][j], e) for j in range(3)) for i in range(3))
def matpow(M, k):
    R = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    for _ in range(k): R = matmul(R, M)
    return R

def perm_of(M, e=0):
    """point permutation of x -> M x^(sigma^e)"""
    out = []
    for p in pts:
        v = (frob_e(p[0], e), frob_e(p[1], e), frob_e(p[2], e)) if e else p
        out.append(idx[norm(matvec(M, v))])
    return tuple(out)
IDP = tuple(range(N))
def compose(g, h):  # g after h
    return tuple(g[i] for i in h)
def perm_order(g):
    seen = [False] * N; o = 1
    for i in range(N):
        if not seen[i]:
            c = 0; j = i
            while not seen[j]:
                seen[j] = True; j = g[j]; c += 1
            o = o * c // gcd(o, c)
    return o
def perm_pow(g, k):
    r = IDP
    b = g
    while k:
        if k & 1: r = compose(b, r)
        b = compose(b, b); k >>= 1
    return r
def closure(gens, cap):
    elems = {IDP}; frontier = [IDP]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = compose(g, x)
                if y not in elems:
                    elems.add(y); new.append(y)
                    if len(elems) > cap: return None
        frontier = new
    return elems
def line_perm(g):
    return tuple(join[g[pl[0]]][g[pl[1]]] for pl in pts_on)

def orbits_of(gens, n, getperm):
    parent = list(range(n))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    for g in gens:
        pg = getperm(g)
        for i in range(n):
            a, b = find(i), find(pg[i])
            if a != b: parent[a] = b
    orb = {}
    for i in range(n): orb.setdefault(find(i), []).append(i)
    return sorted(orb.values(), key=lambda o: (-len(o), o[0]))

seen_inv = {}
problems = []
def register(gens, label, mats):
    """gens: list of point perms. Computes group order (cap), orbits, invariant; stores if new."""
    G = closure(gens, MAXORD)
    if G is None or len(G) < 2: return False
    order = len(G)
    porb = orbits_of(gens, N, lambda g: g)
    lorb = orbits_of(gens, N, line_perm)
    where = [0] * N
    for j, o in enumerate(porb):
        for p in o: where[p] = j
    A = []
    for lo in lorb:
        row = [0] * len(porb)
        for p in pts_on[lo[0]]: row[where[p]] += 1
        A.append(row)
    inv = (order, tuple(sorted(len(o) for o in porb)),
           tuple(sorted((len(lorb[L]), tuple(sorted((len(porb[j]), A[L][j]) for j in range(len(porb)) if A[L][j]))) for L in range(len(lorb)))))
    if inv in seen_inv: return False
    seen_inv[inv] = len(problems)
    problems.append((order, label, mats, porb, lorb, A))
    return True

def write_problem(k, prob):
    order, label, mats, porb, lorb, A = prob
    with open(os.path.join(outdir, "g%05d.txt" % k), "w") as f:
        f.write("%d %d %d %s\n" % (q, N, order, label))
        f.write("# gens " + " | ".join(" ".join(str(x) for row in M for x in row) + (" f%d" % e) for (M, e) in mats) + "\n")
        f.write("%d\n" % len(porb))
        f.write(" ".join(str(len(o)) for o in porb) + "\n")
        for o in porb: f.write(" ".join(map(str, o)) + "\n")
        f.write("%d\n" % len(lorb))
        f.write(" ".join(str(len(o)) for o in lorb) + "\n")
        for row in A: f.write(" ".join(map(str, row)) + "\n")

# ---------------- elements: rational canonical forms ----------------
def divisors(n): return [d for d in range(1, n + 1) if n % d == 0]
elements = []   # (M, e, perm, order)
mats = []
for c0 in range(1, q):
    for c1 in range(q):
        for c2 in range(q):
            mats.append(((0, 0, c0), (1, 0, c1), (0, 1, c2)))
for b in range(2, q) if q != 16 else range(2, 16):
    mats.append(((1, 0, 0), (0, 1, 0), (0, 0, b)))
mats.append(((1, 0, 0), (0, 1, 1), (0, 0, 1)))
frob_list = [0] if FROBPOW == 1 else [0, 1, 2]
random.shuffle(mats)
sys.stderr.write("q=%d N=%d candidate matrices %d\n" % (q, N, len(mats)))

cyc = []  # (gperm, M, e, d)
cyc_seen = set()
for e in frob_list:
    mlist = mats if e == 0 else mats[:1500]
    for M in mlist:
        if det(M) == 0: continue
        g = perm_of(M, e)
        o = perm_order(g)
        for d in divisors(o):
            if d < 2 or d > MAXORD: continue
            h = perm_pow(g, o // d)
            # cheap cyclic-subgroup dedup: by the set generated
            key = min(perm_pow(h, k) for k in range(1, d) if gcd(k, d) == 1)
            if key in cyc_seen: continue
            cyc_seen.add(key)
            Me = matpow(M, o // d) if e == 0 else None
            # matrix of h for semilinear case: (M,e)^j = M M^s M^{s^2}..., compute explicitly
            if e != 0:
                R = ((1, 0, 0), (0, 1, 0), (0, 0, 1)); er = 0
                for _ in range(o // d):
                    R = matmul(M, mfrob(R, e)); er = (er + e) % FROBPOW
                # (M,e)(R,er): x -> M (R x^{s^er})^{s^e} = M R^{s^e} x^{s^(er+e)}
                Me = R; ee = er
            else:
                ee = 0
            if register([h], "C%d" % d + ("" if ee == 0 else "s%d" % ee), [(Me, ee)]):
                cyc.append((h, Me, ee, d))
sys.stderr.write("cyclic classes: %d\n" % len(cyc))

# ---------------- normalizer extensions ----------------
def nullspace(rows, ncols):
    rows = [list(r) for r in rows]
    piv = []; r = 0
    for c in range(ncols):
        pr = None
        for i in range(r, len(rows)):
            if rows[i][c]: pr = i; break
        if pr is None: continue
        rows[r], rows[pr] = rows[pr], rows[r]
        iv = INV[rows[r][c]]
        rows[r] = [MUL[iv][x] for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [SUB[x][MUL[f][y]] for x, y in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fc in free:
        v = [0] * ncols; v[fc] = 1
        for i, pc in enumerate(piv):
            v[pc] = NEG[rows[i][fc]]
        basis.append(v)
    return basis

def normalizing(Mg, eg, d, budget):
    """elements (H, eh) with H Mg^{s^eh} = lam * Mg^k H  (only for linear generator eg==0 handled exactly)."""
    out = []
    if eg != 0: return out
    Gk = [None] + [matpow(Mg, k) for k in range(1, d + 1)]
    dg = det(Mg)
    for eh in frob_list:
        Gs = mfrob(Mg, eh)
        dgs = det(Gs)
        for k in range(1, d):
            if gcd(k, d) != 1: continue
            dk = det(Gk[k])
            for lam in range(1, q):
                # det condition: dgs = lam^3 dk
                if MUL[MUL[MUL[lam][lam]][lam]][dk] != dgs: continue
                rows = []
                B = Gk[k]
                for i in range(3):
                    for j in range(3):
                        row = [0] * 9
                        # (H Gs)_{ij} = sum_t H_it Gs_tj ; (lam B H)_{ij} = lam sum_t B_it H_tj
                        for t in range(3):
                            row[i * 3 + t] = ADD[row[i * 3 + t]][Gs[t][j]]
                            row[t * 3 + j] = SUB[row[t * 3 + j]][MUL[lam][B[i][t]]]
                        rows.append(row)
                basis = nullspace(rows, 9)
                if not basis: continue
                tries = min(budget, 3 * len(basis) * len(basis) + 4)
                for _ in range(tries):
                    v = [0] * 9
                    for bvec in basis:
                        c = random.randrange(q)
                        if c: v = [ADD[x][MUL[c][y]] for x, y in zip(v, bvec)]
                    H = ((v[0], v[1], v[2]), (v[3], v[4], v[5]), (v[6], v[7], v[8]))
                    if det(H) == 0: continue
                    out.append((H, eh))
    return out

ncyc = len(cyc)
for ci, (h, Mg, eg, d) in enumerate(cyc):
    if eg != 0 or d > MAXORD // 2: continue
    cands = normalizing(Mg, eg, d, 12)
    random.shuffle(cands)
    cands = cands[:120 * BIG]
    good = []
    for (H, eh) in cands:
        hp = perm_of(H, eh)
        o = perm_order(hp)
        if o * 1 > MAXORD * 4: continue
        # reduce h to small order modulo <g>: try powers
        if register([h, hp], "C%d.N" % d, [(Mg, eg), (H, eh)]):
            good.append((hp, H, eh))
    # three-generator groups
    for _ in range(min(30 * BIG, len(good) * len(good))):
        if len(good) < 2: break
        a, b = random.sample(good, 2)
        register([h, a[0], b[0]], "C%d.NN" % d, [(Mg, eg), (a[1], a[2]), (b[1], b[2])])
    if ci % 50 == 0:
        sys.stderr.write("  ext %d/%d problems %d\n" % (ci, ncyc, len(problems)))

# ---------------- PGL(2,q) on a conic: random small subgroups ----------------
def sym2(a, b, c, d):
    two = ADD[1][1]
    return ((MUL[a][a], MUL[two][MUL[a][b]], MUL[b][b]),
            (MUL[a][c], ADD[MUL[a][d]][MUL[b][c]], MUL[b][d]),
            (MUL[c][c], MUL[two][MUL[c][d]], MUL[d][d]))
pgl2 = []
for _ in range(4000 * BIG):
    a, b, c, dd = (random.randrange(q) for _ in range(4))
    if SUB[MUL[a][dd]][MUL[b][c]] == 0: continue
    M = sym2(a, b, c, dd)
    g = perm_of(M)
    o = perm_order(g)
    if o <= (30 if BIG == 1 else 60): pgl2.append((g, M, o))
before = len(problems)
for _ in range(3000 * BIG):
    x, y = random.sample(pgl2, 2)
    register([x[0], y[0]], "PGL2sub", [(x[1], 0), (y[1], 0)])
sys.stderr.write("conic subgroups added: %d\n" % (len(problems) - before))

# ---------------- monomial group (q-1)^2:S3: random small subgroups ----------------
mono = []
perms3 = [(0, 1, 2), (1, 2, 0), (2, 0, 1), (1, 0, 2), (0, 2, 1), (2, 1, 0)]
for _ in range(3000):
    s = random.choice(perms3)
    dvals = (1, random.randrange(1, q), random.randrange(1, q))
    M = [[0] * 3 for _ in range(3)]
    for i in range(3): M[i][s[i]] = dvals[i]
    M = tuple(tuple(r) for r in M)
    for e in frob_list:
        g = perm_of(M, e)
        o = perm_order(g)
        if o <= 30: mono.append((g, M, e))
before = len(problems)
for _ in range(3000 * BIG):
    x, y = random.sample(mono, 2)
    register([x[0], y[0]], "MONsub", [(x[1], x[2]), (y[1], y[2])])
sys.stderr.write("monomial subgroups added: %d\n" % (len(problems) - before))

if q == 16:
    # subfield GF(4) = {0,1,a^5,a^10}: PGammaL(3,4)-type small subgroups
    F4 = [0, 1, EXP[5], EXP[10]]
    sub = []
    for _ in range(6000):
        M = tuple(tuple(random.choice(F4) for _ in range(3)) for _ in range(3))
        if det(M) == 0: continue
        for e in (0, 1, 2):
            g = perm_of(M, e)
            o = perm_order(g)
            if o <= 30: sub.append((g, M, e))
    before = len(problems)
    for _ in range(3000 * BIG):
        x, y = random.sample(sub, 2)
        register([x[0], y[0]], "GF4sub", [(x[1], x[2]), (y[1], y[2])])
    sys.stderr.write("GF(4)-subplane subgroups added: %d\n" % (len(problems) - before))

# ---------------- write ----------------
with open(os.path.join(outdir, "inc.txt"), "w") as f:
    f.write("%d %d\n" % (q, N))
    for pl in pts_on: f.write(" ".join(map(str, pl)) + "\n")
with open(os.path.join(outdir, "pts.txt"), "w") as f:
    for p in pts: f.write("%d %d %d\n" % p)
problems.sort(key=lambda pr: (-pr[0], len(pr[3])))
with open(os.path.join(outdir, "index.txt"), "w") as f:
    for k, pr in enumerate(problems):
        write_problem(k, pr)
        f.write("g%05d order=%d orbits=%d lineorbits=%d %s\n" % (k, pr[0], len(pr[3]), len(pr[4]), pr[1]))
sys.stderr.write("total problems: %d\n" % len(problems))
