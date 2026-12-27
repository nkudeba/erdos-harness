"""For a two-block array from rms.py (zero row, block 1, block 2), try new columns equal to c1*column l on block 1 and
c2*column l' on block 2 (0 on the zero row); report the choice leaving the fewest uncovered (i, j, new) items, and write
the base with that column appended.  usage: splice.py rms.txt q out.txt"""
import sys, itertools
path, q, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
R = [list(map(int, l.split())) for l in open(path) if l.strip() and not l.startswith("#")]
N, k = len(R), len(R[0]); h = (N - 1) // 2
cols = list(zip(*R))
pairs = list(itertools.combinations(range(k), 2))
def uncovered(z):
    tot = 0
    for i, j in pairs:
        ci, cj = cols[i], cols[j]
        tot += q ** 3 - len({(ci[r], cj[r], z[r]) for r in range(N)})
    return tot
# scalar multiplication on symbols: for prime q symbols are field elements; for q a prime power the symbol map from
# rms.py is 0 -> 0, a^(kn) -> k+1, i.e. multiplicative; scaling by a^(cn) maps symbol s>0 to ((s-1+c) mod (q-1)) + 1
def scale(s, c): return 0 if s == 0 else ((s - 1 + c) % (q - 1)) + 1
best = None
for l, lp in [(0, x) for x in range(1, k)] if len(sys.argv) > 4 and sys.argv[4] == "l0" else itertools.permutations(range(k), 2):
    z = [0] + list(cols[l][1:h + 1]) + list(cols[lp][h + 1:])
    u = uncovered(z)
    if best is None or u < best[0]: best = (u, l, lp)
u, l, lp = best
print("best splice l, l' =", l, lp, "uncovered", u, "of", len(pairs) * q ** 3)
z = [0] + list(cols[l][1:h + 1]) + list(cols[lp][h + 1:])
with open(out, "w") as f:
    f.write(f"# base {path} with spliced column (block1 = col {l}, block2 = col {lp}) appended; uncovered {u}\n")
    for r in range(N): f.write(" ".join(map(str, R[r] + [z[r]])) + "\n")
