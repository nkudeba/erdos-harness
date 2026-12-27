"""Greedy week by week (as in the constraint-programming literature on the social golfer problem): fill each new week group by group, most constrained players first; restart the week at random when it gets stuck, stop when a week cannot be found."""
import random
import time


def low(m):
    return (m & -m).bit_length() - 1


def pick(m, v, rng):
    r = rng.randrange(v)
    return low(m >> r) + r if m >> r else low(m)


def one_week(v, g, s, met, rng, tries=8):
    free = (1 << v) - 1
    groups = []
    for _ in range(g):
        best, opt = -1, 1 << 30
        for _ in range(tries):
            p = pick(free, v, rng)
            k = (free & ~met[p]).bit_count()
            if k < opt:
                best, opt = p, k
        p = best
        free &= ~(1 << p)
        grp, cand = [p], free & ~met[p]
        for need in range(s - 1, 0, -1):
            if cand.bit_count() < need:
                return None
            best, opt = -1, 1 << 30
            for _ in range(tries):
                c = pick(cand, v, rng)
                left = (cand & ~met[c]).bit_count()
                if left < need - 1:
                    continue
                k = (free & ~met[c]).bit_count()
                if k < opt:
                    best, opt = c, k
            if best < 0:
                return None
            grp.append(best)
            free &= ~(1 << best)
            cand &= ~met[best]
        groups.append(grp)
    return groups


def extend(g, s, weeks, t0, budget=1.6):
    v = g * s
    rng = random.Random(12345)
    met = [1 << p for p in range(v)]

    def add(wk):
        for grp in wk:
            m = 0
            for p in grp:
                m |= 1 << p
            for p in grp:
                met[p] |= m
    for wk in weeks:
        add(wk)
    top = (v - 1) // (s - 1)
    while len(weeks) < top:
        wk = None
        while wk is None and time.process_time() - t0 < budget:
            wk = one_week(v, g, s, met, rng)
        if wk is None:
            break
        weeks.append(wk)
        add(wk)
    return weeks


def solve(x):
    return extend(x["g"], x["s"], [], time.process_time())
