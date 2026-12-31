"""Refutation by failed-literal lookahead + bounded branching on top of lazy4.Engine.

refute(E, assumptions, depth, opts) returns (True, proof_tree) if the current permanent facts of E
together with `assumptions` are contradictory, as shown by:
  - unit propagation (rules of lazy4) of the assumptions, or
  - failed literals: a class X with X=1 and X=0 both propagating to contradictions, or X=b
    contradicting, after which X=1-b is added (inside this branch) and the loop repeats, or
  - (depth > 0) a split on some class X, both branches refuted recursively.
Every step is a sound inference, so a returned True is a proof.  The engine state is restored on
return.  proof_tree records the steps for the log / replay.
"""
import time

def frontier(E, lmax, top):
    """unassigned classes adjacent to assigned ones, ranked by their strongest one-sided pressure."""
    val = E.val
    cand = []
    for g, c in E.cnt.items():
        if g in val or g.bit_count() > lmax:
            continue
        c0 = c & 0xFFFFF; c1 = c >> 20
        cand.append((max(c0, c1), c0 + c1, g))
    cand.sort(reverse=True)
    return [g for _, _, g in cand[:top]]

def refute(E, assumptions, depth, opts, stats=None):
    if stats is None:
        stats = {'probes': 0}
    mark = len(E.trail)
    lmax = opts.get('lmax', 10 ** 9); top = opts.get('top', 60); budget = opts.get('budget', 50000)
    rounds = opts.get('rounds', 6)
    steps = []
    r, _ = E.run_many(assumptions, 10 ** 9, opts.get('bigbudget', 2 * 10 ** 6), True)
    if r == 'conflict':
        return True, ('prop', assumptions)
    if r == 'abort':
        return False, None
    try:
        for rd in range(rounds):
            changed = False
            scores = []
            cl = [X for X in opts.get('cands', []) if X not in E.val]
            fr = frontier(E, lmax, top) if top > 0 else []
            seen = set(cl)
            for X in cl + [X for X in fr if X not in seen]:
                if X in E.val:
                    continue
                if time.time() > E.deadline:
                    return False, None
                res = {}
                sz = {}
                for b in (1, 0):
                    stats['probes'] += 1
                    res[b], sz[b] = E.run(X, b, 10 ** 9, budget, False)
                if res[1] == 'conflict' and res[0] == 'conflict':
                    steps.append(('both', X))
                    return True, ('fl', assumptions, steps)
                for b in (1, 0):
                    if res[b] == 'conflict':
                        r2, _ = E.run(X, 1 - b, 10 ** 9, opts.get('bigbudget', 2 * 10 ** 6), True)
                        steps.append(('unit', X, 1 - b))
                        if r2 == 'conflict':
                            return True, ('fl', assumptions, steps)
                        if r2 == 'abort':
                            return False, None
                        changed = True
                        break
                else:
                    if res[1] == 'ok' and res[0] == 'ok':
                        scores.append((min(sz[0], sz[1]), sz[0] + sz[1], X))
            if not changed:
                break
        if depth > 0 and scores:
            scores.sort(reverse=True)
            for _, _, X in scores[:opts.get('tries', 3)]:
                if X in E.val:
                    continue
                ok1, t1 = refute(E, [(X, 1)], depth - 1, opts, stats)
                if not ok1:
                    continue
                ok0, t0 = refute(E, [(X, 0)], depth - 1, opts, stats)
                if ok0:
                    return True, ('split', assumptions, steps, X, t1, t0)
                # X = 1 refuted inside this branch: keep X = 0 and continue one more level
                r2, _ = E.run(X, 0, 10 ** 9, opts.get('bigbudget', 2 * 10 ** 6), True)
                steps.append(('unit-split', X, 0, t1))
                if r2 == 'conflict':
                    return True, ('fl', assumptions, steps)
        return False, None
    finally:
        E.undo(mark)

def tree_size(t):
    if t is None: return 0
    if t[0] == 'prop': return 1
    if t[0] == 'fl': return 1 + sum(tree_size(s[3]) if s[0] == 'unit-split' else 0 for s in t[2])
    if t[0] == 'split': return 1 + tree_size(t[4]) + tree_size(t[5])
    return 1
