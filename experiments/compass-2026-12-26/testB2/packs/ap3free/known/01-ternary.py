"""The greedy set: 1 + m for every m whose ternary digits are all 0 or 1 (the Szekeres / Erdos-Turan set, which greedy insertion in increasing order produces)."""


def solve(x):
    n = x["N"]
    out, p = [1], 1
    while p < n:
        out += [v + p for v in out if v + p <= n]
        p *= 3
    return out
