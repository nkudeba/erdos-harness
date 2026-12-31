# Exhaustive search (DFS with propagation, no external solver): is there a non-constant f: {0,1}^n -> {0,1} invariant under a
# given transitive permutation group with s(f) <= S? Variables are orbits. f(0) = 0 wlog. Returns a witness or proves none exists.
import sys, time
sys.setrecursionlimit(100000)
def orbits(n, gens):
    N = 1 << n; orb = [-1] * N; reps = []
    def ap(x, p):
        y = 0
        for i in range(n):
            if x >> i & 1: y |= 1 << p[i]
        return y
    for x in range(N):
        if orb[x] < 0:
            k = len(reps); reps.append(x); stack = [x]; orb[x] = k
            while stack:
                z = stack.pop()
                for p in gens:
                    w = ap(z, p)
                    if orb[w] < 0: orb[w] = k; stack.append(w)
    return orb, len(reps)
def search(n, gens, S, tlimit=500):
    N = 1 << n; orb, K = orbits(n, gens)
    # constraint per orbit representative suffices (invariance): count neighbour orbits with multiplicity
    rep = {}
    for x in range(N): rep.setdefault(orb[x], x)
    nb = [[orb[rep[k] ^ (1 << i)] for i in range(n)] for k in range(K)]
    users = [[] for _ in range(K)]            # orbits whose constraint mentions orbit j
    for k in range(K):
        for j in set(nb[k] + [k]): users[j].append(k)
    val = [-1] * K; trail = []; t0 = time.time(); nodes = [0]
    def ok_and_propagate(start):
        q = list(start)
        while q:
            j = q.pop()
            for k in users[j]:
                vk = val[k]
                c = [0, 0, 0]  # count of neighbour values 0, 1, unassigned
                for m in nb[k]: c[val[m] if val[m] >= 0 else 2] += 1
                if vk >= 0:
                    diff = c[1 - vk]
                    if diff > S: return False
                    if diff == S and c[2]:
                        for m in nb[k]:
                            if val[m] < 0: val[m] = vk; trail.append(m); q.append(m)
                else:
                    for v in (0, 1):
                        if c[1 - v] > S:           # value v impossible for k
                            if c[v] > S: return False
                            val[k] = 1 - v; trail.append(k); q.append(k); break
        return True
    found = []
    def dfs():
        nodes[0] += 1
        if time.time() - t0 > tlimit: raise TimeoutError
        try: j = val.index(-1)
        except ValueError:
            if any(val): found.append(list(val)); return True
            return False
        for v in (1, 0):
            mark = len(trail); val[j] = v; trail.append(j)
            if ok_and_propagate([j]) and dfs(): return True
            while len(trail) > mark: val[trail.pop()] = -1
        return False
    val[orb[0]] = 0; trail.append(orb[0])
    if not ok_and_propagate([orb[0]]): return "NONE", K, nodes[0]
    # non-constant: require some orbit = 1; dfs finds any full assignment with a 1 (tries 1 first)
    try: r = dfs()
    except TimeoutError: return "TIMEOUT", K, nodes[0]
    if r:
        f = found[0]; ones = [x for x in range(N) if f[orb[x]] == 1]
        s = max(sum(f[orb[x]] != f[orb[x ^ (1 << i)]] for i in range(n)) for x in range(N))
        return ("FOUND s=%d" % s), K, ones[:6]
    return "NONE", K, nodes[0]
def cyc(n): return [[(i + 1) % n for i in range(n)]]
def prod(a, b):
    return [[((i + 1) % a) * b + j for i in range(a) for j in range(b)], [i * b + (j + 1) % b for i in range(a) for j in range(b)]]
if __name__ == "__main__":
    S = int(sys.argv[1]); todo = sys.argv[2:]
    for spec in todo:
        if "x" in spec: a, b = map(int, spec.split("x")); n, g = a * b, prod(a, b)
        else: n, g = int(spec), cyc(int(spec))
        t = time.time(); print(spec, "n=%d" % n, "s<=%d:" % S, search(n, g, S), "%.1fs" % (time.time() - t), flush=True)
