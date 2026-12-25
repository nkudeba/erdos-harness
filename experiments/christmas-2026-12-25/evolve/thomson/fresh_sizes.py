#!/usr/bin/env python3
"""Second check of the frozen programs at sizes drawn after every program was frozen, with an energy written apart from score.py.

    python fresh_sizes.py <seed> <p32,p31,...>

The first search island had read the list of held-out sizes in task.json, so those sizes were not blind for it. These are."""
import importlib.util
import json
import math
import random
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent


def energy(x):
    """Sum of 1/|x_i - x_j| over i < j, by row blocks from inner products (score.py uses coordinate differences)."""
    import numpy as np
    e, near = [], 9.0
    for a in range(0, len(x), 512):
        b = x[a:a + 512]
        d2 = 2.0 - 2.0 * (b @ x[a:].T)
        d2[np.arange(len(b)), np.arange(len(b))] = np.inf
        near = min(near, float(d2.min()))
        inv = 1.0 / np.sqrt(d2)
        e.append(float(inv[:, len(b):].sum()) + 0.5 * float(inv[:, :len(b)].sum()))
    return math.fsum(e), math.sqrt(near)


def one(job):
    import numpy as np
    name, n = job
    spec = importlib.util.spec_from_file_location(name, HERE / "programs" / f"{name}.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    t = time.time()
    x = np.asarray(m.build(n), dtype=float)
    t = time.time() - t
    if x.shape != (n, 3) or not np.isfinite(x).all() or abs((x * x).sum(1) - 1).max() > 1e-9:
        return name, n, None, None, t
    e, near = energy(x / np.sqrt((x * x).sum(1))[:, None])
    return name, n, -(e - n * n / 2) / n ** 1.5, near * math.sqrt(n), t


if __name__ == "__main__":
    rng, names = random.Random(int(sys.argv[1])), sys.argv[2].split(",")
    sizes = sorted(round(math.exp(rng.uniform(math.log(300), math.log(24000)))) for _ in range(12))
    with ProcessPoolExecutor(3) as ex:
        rows = list(ex.map(one, [(p, n) for n in reversed(sizes) for p in names]))
    by = {(p, n): (c, s, t) for p, n, c, s, t in rows}
    print("sizes", sizes)
    for n in sizes:
        print(f"{n:6d}  " + "  ".join(f"{p} {by[p, n][0]:.5f}" if by[p, n][0] else f"{p} INVALID" for p in names))
    for p in names:
        ok = [by[p, n] for n in sizes if by[p, n][0]]
        print(p, json.dumps({"mean": round(sum(c for c, _, _ in ok) / len(ok), 6), "min": round(min(c for c, _, _ in ok), 6), "valid": len(ok),
                             "closest pair x sqrt(n)": round(min(s for _, s, _ in ok), 3), "slowest s": round(max(t for *_, t in ok), 2)}))
