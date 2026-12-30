"""Independent referee checker for the A_k construction (Green 16 / Zhao).

Built only from the text of ANSWER.md:
  c in {0,1}^k, x(c)=sum c_i L^i, v(c)=sum c_i K^i, r(c)=f(v(c)) mod P,
  a(c) = 1 + x(c) + M*r(c), default L=7, K=4, M=7^k, f = square.

Exhaustive check: every pair of distinct triples (x,y,z),(x',y',z') in A^3
with x+2y+3z = x'+2y'+3z' is tested against the LITERAL per-value definition
of triviality (for each value a, total coefficient of variables equal to a is
the same on both sides).  Equal sums are found by sorting all |A|^3 sums,
bucketed by (sum mod NB) to keep memory small.
"""
import itertools, sys, time
import numpy as np


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def next_prime(n):  # least prime > n
    p = n + 1
    while not is_prime(p):
        p += 1
    return p


def prev_prime(n):  # largest prime <= n
    p = n
    while not is_prime(p):
        p -= 1
    return p


def build(k, L=7, K=4, P=None, M=None, f=lambda v: v * v, offset=1, use_check=True):
    if P is None:
        P = next_prime(4 ** k)
    if M is None:
        M = L ** k
    A = []
    for c in itertools.product((0, 1), repeat=k):
        x = sum(ci * L ** i for i, ci in enumerate(c))
        v = sum(ci * K ** i for i, ci in enumerate(c))
        r = f(v) % P if use_check else 0
        A.append(offset + x + M * r)
    return A


def weight(t):
    d = {}
    for coef, val in zip((1, 2, 3), t):
        d[val] = d.get(val, 0) + coef
    return d


def literal_trivial(t1, t2):
    return weight(t1) == weight(t2)


def check_set(A, max_report=5, NB=None, verbose=False):
    """Return dict with number of equal-sum pairs, nontrivial examples, etc."""
    A = sorted(set(A))
    m = len(A)
    arr = np.array(A, dtype=np.int64)
    assert 6 * int(arr.max()) < 2 ** 62
    total = m ** 3
    if NB is None:
        NB = max(1, total // 20_000_000 + (1 if total % 20_000_000 else 0))
    yz = (2 * arr[:, None] + 3 * arr[None, :]).ravel()  # index iy*m+iz
    chunk = max(1, 20_000_000 // (m * m))
    pairs = 0          # equal-sum pairs of distinct triples
    trivial_pairs = 0
    nontriv = []
    max_group = 1
    for b in range(NB):
        S_list, I_list = [], []
        for x0 in range(0, m, chunk):
            xs = arr[x0:x0 + chunk]
            s = (xs[:, None] + yz[None, :]).ravel()
            if NB > 1:
                mask = (s % NB) == b
                idx = np.nonzero(mask)[0]
                S_list.append(s[idx])
                I_list.append(idx + x0 * m * m)
            else:
                S_list.append(s)
                I_list.append(np.arange(s.size, dtype=np.int64) + x0 * m * m)
        S = np.concatenate(S_list)
        I = np.concatenate(I_list)
        del S_list, I_list
        order = np.argsort(S, kind='stable')
        S = S[order]
        I = I[order]
        eq = np.nonzero(S[1:] == S[:-1])[0]
        if eq.size == 0:
            continue
        # group equal runs
        starts = eq[np.concatenate(([True], eq[1:] != eq[:-1] + 1))]
        for st in starts:
            en = st + 1
            while en + 1 < S.size and S[en + 1] == S[st]:
                en += 1
            grp = I[st:en + 1]
            max_group = max(max_group, len(grp))
            trips = []
            for g in grp:
                g = int(g)
                ix, rem = divmod(g, m * m)
                iy, iz = divmod(rem, m)
                trips.append((A[ix], A[iy], A[iz]))
            for t1, t2 in itertools.combinations(trips, 2):
                assert t1[0] + 2 * t1[1] + 3 * t1[2] == t2[0] + 2 * t2[1] + 3 * t2[2]
                pairs += 1
                if literal_trivial(t1, t2):
                    trivial_pairs += 1
                elif len(nontriv) < max_report:
                    nontriv.append((t1, t2))
    n_nontriv = pairs - trivial_pairs
    return dict(m=m, pairs=pairs, trivial_pairs=trivial_pairs, nontrivial_pairs=n_nontriv,
                expected_forced=m * (m - 1) // 2, max_group=max_group,
                examples=nontriv[:max_report], maxA=int(arr.max()), minA=int(arr.min()))


if __name__ == '__main__':
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    for k in range(1, kmax + 1):
        t = time.time()
        for label, P in (('Pmin', next_prime(4 ** k)), ('Pmax', prev_prime(2 * 4 ** k))):
            A = build(k, P=P)
            res = check_set(A)
            ok = (res['nontrivial_pairs'] == 0 and res['trivial_pairs'] == res['expected_forced']
                  and res['m'] == 2 ** k and res['minA'] >= 1 and res['maxA'] <= 2 * 28 ** k)
            print(f"k={k} {label} P={P} |A|={res['m']} maxA={res['maxA']} 2*28^k={2*28**k} "
                  f"pairs={res['pairs']} forced={res['expected_forced']} nontriv={res['nontrivial_pairs']} "
                  f"maxgroup={res['max_group']} OK={ok} ({time.time()-t:.1f}s)", flush=True)
