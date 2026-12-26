"""Plays the game out by brute force up to entries M and tests every claim of PROOF.md on the result. The P-positions come from the rules alone
(each one found marks all larger positions that can move to it), not from the greedy description. Usage: python check_game.py [M]"""
import sys


def p_positions(m):
    hit = [bytearray(m + 1) for _ in range(m + 1)]
    out = []
    for s in range(0, 2 * m + 1, 3):
        for a in range(max(0, s - m), min(m, s) + 1):
            b = s - a
            if hit[a][b]:
                continue
            out.append((a, b))
            for da, db in ((3, 0), (0, 3), (2, 1), (1, 2)):
                x, y = a + da, b + db
                while x <= m and y <= m:
                    hit[x][y] = 1
                    x, y = x + da, y + db
    return out


def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)


m = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
S = p_positions(m)
f = [(a - 2 * b) // 3 for a, b in S]
need(len(S) == len(set(S)) and all((b, a) in set(S) for a, b in S[:200]), "symmetry")
need(len(set(f)) == len(f), "f is injective")
top = m // 4                                     # every P-position whose smaller entry is at most this lies inside the box (entries below 4b + 4)
row = {b: a for a, b in S}
need(all(b in row for b in range(top)), "one P-position in every row")
kinds = {0: 0, 1: 0, 2: 0, "Y": 0}
ys, taken = [0], {}
for b in range(1, top):
    a = row[b]
    for q in ((a - 2 * b) // 3, (b - 2 * a) // 3):
        if a >= b and q < 0:
            taken[-q] = b                        # the stage at which this negative value appears
    if a < b:
        continue
    j, i = divmod(b, 3)
    if a == 3 * j + 2 * i and j >= 1:
        kinds[i] += 1
        need((a - 2 * b) // 3 == -j and (b - 2 * a) // 3 == -(j + i), "values of type Z")
    else:
        ys.append(b)
        n = len(ys) - 1
        kinds["Y"] += 1
        need(a == 2 * b + 3 * n and (a - 2 * b) // 3 == n and (b - 2 * a) // 3 == -(b + 2 * n), "type Y")
xs, ws = [2 * y + 3 * n for n, y in enumerate(ys)], [y + 2 * n for n, y in enumerate(ys)]
need(all(v - u >= 5 for u, v in zip(xs, xs[1:])) and all(v - u >= 3 for u, v in zip(ws, ws[1:])), "(3), the gaps")
last = (top - 3) // 3
need(all(k in taken and taken[k] <= 3 * k + 2 for k in range(1, last)), "(T): -m appears by stage 3m + 2")
X, W = set(xs), set(ws)
late = [k for k in range(1, last) if taken[k] > 3 * k]
need(all(3 * k in X for k in late), "a late value has 3m in X")
need(all(k + 1 in W for k in range(1, last) if taken[k] == 3 * k + 2), "a value two stages late has m + 1 in W")
print(f"entries up to {m}: {len(S)} P-positions, stages up to {top}, types {kinds}, -1 to -{last - 1} all attained by stage 3m + 2, {len(late)} of them late")
