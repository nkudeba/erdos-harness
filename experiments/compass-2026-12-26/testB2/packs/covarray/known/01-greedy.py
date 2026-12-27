"""AETG greedy (Cohen, Dalal, Fredman, Patton 1997), rerun with new seeds while time allows: add one row at a time, the best of up to 50 candidates; a candidate starts from a column-symbol in the most uncovered pairs, then takes the other columns in random order, each given the symbol covering the most uncovered pairs so far."""
import random
import time


def aetg(k, v, t0, budget, seed):
    rng = random.Random(seed)
    full = (1 << (k * v)) - 1
    G = [[full & ~(((1 << v) - 1) << (d * v)) for a in range(v)] for d in range(k)]
    left = k * (k - 1) // 2 * v * v
    rows, cols, tries = [], list(range(k)), 50
    while left:
        t1 = time.process_time()
        cnt = [G[d][a].bit_count() for d in range(k) for a in range(v)]
        top = max(cnt)
        starts = [i for i, c in enumerate(cnt) if c == top]
        best, gain = None, -1
        for _ in range(tries):
            d0, a0 = divmod(rng.choice(starts), v)
            row = [0] * k
            row[d0] = a0
            R = 1 << (d0 * v + a0)
            rng.shuffle(cols)
            for d in cols:
                if d != d0:
                    g = G[d]
                    sc = [(g[a] & R).bit_count() for a in range(v)]
                    m = max(sc)
                    a = rng.choice([a for a in range(v) if sc[a] == m])
                    row[d] = a
                    R |= 1 << (d * v + a)
            new = sum((G[d][a] & R).bit_count() for d, a in enumerate(row)) // 2
            if new > gain:
                best, gain, keep = row, new, R
        for d, a in enumerate(best):
            G[d][a] &= ~keep
        rows.append(best)
        left -= gain
        spent = time.process_time() - t1
        rest = budget - (time.process_time() - t0)
        need = 2 + left / max(1, gain)
        tries = max(1, min(50, int(tries * rest / (need * spent + 1e-9))))
    return rows


def solve(x):
    t0, best, seed = time.process_time(), None, 0
    while True:
        t1 = time.process_time()
        rows = aetg(x["k"], x["v"], t0, 1.6, seed)
        if best is None or len(rows) < len(best):
            best = rows
        seed += 1
        if 2 * (time.process_time() - t1) > 1.6 - (time.process_time() - t0):
            return best
