"""The social golfer problem: g*s players, each week split into g groups of s, no two players in a group together twice.
A player meets s - 1 new players a week, so there are at most W = floor((g s - 1) / (s - 1)) weeks; the mark is
(w - 1) / (W - 1) for w valid weeks."""
import random
from itertools import combinations


def prime_power(n):
    if n < 2:
        return False
    p = 2
    while p * p <= n:
        if n % p == 0:
            while n % p == 0:
                n //= p
            return n == 1
        p += 1
    return True


SIZES = (6, 7, 8, 9, 10)


def bound(g, s):
    return (g * s - 1) // (s - 1)


def instances(size, seed, k):
    """Group sizes s from 6 to 10, g >= s groups, g*s players in [size, 2 size). Left out: g = 1 mod (s - 1), where a
    resolvable design can meet the bound; two in twelve have g a prime power, where the affine construction applies."""
    rng = random.Random(seed)
    pool = [(g, s) for s in SIZES for g in range(s, 2 * size // s + 1)
            if size <= g * s < 2 * size and (g - 1) % (s - 1)]
    field = [p for p in pool if prime_power(p[0])]
    other = [p for p in pool if not prime_power(p[0])]
    out, seen = [], set()
    for i in range(k):
        src = field if i % 6 == 0 else other
        fresh = [p for p in src if p not in seen] or [p for p in pool if p not in seen]
        if not fresh:
            break
        p = rng.choice(fresh)
        seen.add(p)
        out.append({"g": p[0], "s": p[1]})
    rng.shuffle(out)
    return out


def check(x, out):
    g, s = x["g"], x["s"]
    v, top = g * s, bound(g, s)
    if not (isinstance(out, list) and 1 <= len(out) <= top) or s < 2 or g < 1:
        return 0
    everyone, ints, codes = list(range(v)), {int}, []
    for week in out:
        if not (isinstance(week, list) and len(week) == g):
            return 0
        flat = []
        for grp in week:
            if not (isinstance(grp, list) and len(grp) == s):
                return 0
            flat += grp
        if set(map(type, flat)) != ints or sorted(flat) != everyone:
            return 0
        for grp in week:
            codes += [a * v + b for a, b in combinations(sorted(grp), 2)]
    if len(set(codes)) != len(codes):
        return 0
    return (len(out) - 1) / (top - 1) if top > 1 else 0


def decoys(size, seed, k):
    """Fewer groups than the group size: the s players of a group must all be in different groups the next week, so only
    one week exists and every certificate has mark 0."""
    rng = random.Random(seed)
    pool = [(g, s) for s in SIZES for g in range(2, s)]
    return [{"g": g, "s": s} for g, s in rng.sample(pool, min(k, len(pool)))]
