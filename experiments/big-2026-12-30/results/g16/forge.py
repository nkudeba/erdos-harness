"""Forged-failure tests: perturb the construction and confirm the checker catches
nontrivial solutions (so the checker is not vacuous)."""
import random
from refcheck import build, check_set, next_prime, prev_prime, is_prime, literal_trivial


def show(label, A):
    r = check_set(A, max_report=1)
    ex = r['examples'][0] if r['examples'] else None
    print(f"{label:55s} |A|={r['m']:4d} forced={r['expected_forced']:6d} trivial_found={r['trivial_pairs']:6d} "
          f"NONTRIVIAL={r['nontrivial_pairs']:6d} ex={ex}", flush=True)
    return r


k = 6
P = next_prime(4 ** k)
print("== baseline k=6 ==")
show("baseline L=7 K=4 M=7^k P=nextprime(4^k)", build(k))

print("== perturbations (k=6 unless stated) ==")
show("no check coordinate", build(k, use_check=False))
show("linear check r=v mod P", build(k, f=lambda v: v))
show("cubic check r=v^3 mod P", build(k, f=lambda v: v ** 3))
show("K=3 (weights 3^i)", build(k, K=3))
show("K=2 (weights 2^i)", build(k, K=2))
show("L=6 (base 6, carries)", build(k, L=6))
show("L=5", build(k, L=5))
show("L=4", build(k, L=4))
show("M=7^(k-1) (check overlaps x-part)", build(k, M=7 ** (k - 1)))
show("M=7^k/2 ~ (M = (7^k)//2)", build(k, M=(7 ** k) // 2))
for Psmall in (3, 5, 7, 11, 13, 17, 31, 61, 127, 251, 509, 1021):
    show(f"P={Psmall} (too small)", build(k, P=Psmall))
show("P=4096 composite (=4^k)", build(k, P=4096))
show("P=4097 composite", build(k, P=4097))
show("P=2 (even prime)", build(k, P=2))

print("== planted solution ==")
A = build(5)
x, y, z, xp, yp = A[3], A[3], A[7], A[11], A[20]
# want x+2y+3z = xp+2yp+3t  -> t = (x+2y+3z - xp - 2yp)/3
random.seed(1)
planted = None
for _ in range(100000):
    x, y, z, xp, yp = (random.choice(A) for _ in range(5))
    num = x + 2 * y + 3 * z - xp - 2 * yp
    if num > 0 and num % 3 == 0 and num // 3 not in A:
        t = num // 3
        if not literal_trivial((x, y, z), (xp, yp, t)):
            planted = t
            break
print("planted element", planted)
show("A_5 + planted element", A + [planted])

print("== smallest prime P that works, per k (P scanned upward from 2) ==")
for kk in range(2, 7):
    first_ok = None
    fails_above = []
    for Pc in range(2, 4 ** kk + 200):
        if not is_prime(Pc):
            continue
        r = check_set(build(kk, P=Pc), max_report=0)
        if r['nontrivial_pairs'] == 0:
            if first_ok is None:
                first_ok = Pc
        else:
            if first_ok is not None:
                fails_above.append(Pc)
    print(f"k={kk}: 4^k={4**kk} least working prime={first_ok}; failing primes above it (<=4^k+200): "
          f"{fails_above[:15]}{'...' if len(fails_above) > 15 else ''} (count {len(fails_above)})", flush=True)
