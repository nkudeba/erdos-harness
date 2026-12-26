"""Fuzz test of symbolic.T_word (evidence about the code, not part of the proof).
Random words P a^(j+s) M b^(j+u) S; apply T_word up to 12 times; whenever the engine accepts a step, the
instantiated words must equal exact integer iterates for every j from J0 (its own side conditions) to J0+25.
A step the engine refuses (an AssertionError: unsupported shape) is counted, not an error."""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import symbolic as S

def rand_word(rng):
    P = [rng.randint(1, 9)] + [rng.randint(0, 9) for _ in range(rng.randint(0, 4))]
    M = [rng.randint(0, 9) for _ in range(rng.randint(0, 6))]
    Sx = [rng.randint(0, 9) for _ in range(rng.randint(0, 4))]
    w = [('f', d) for d in P] + [('r', rng.randint(0, 9), 1, rng.randint(-2, 2))] + [('f', d) for d in M] \
        + [('r', rng.randint(0, 9), 1, rng.randint(-2, 2))] + [('f', d) for d in Sx]
    return S.normalize(w)

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
steps_ok = refused = mismatches = 0
for trial in range(3000):
    S.CONSTRAINTS.clear()
    w = rand_word(rng)
    for tok in w:
        if tok[0] == 'r': S.need(tok[2], tok[3], "initial run")
    words = [w]
    try:
        for _ in range(12):
            words.append(S.T_word(words[-1]))
    except AssertionError:
        refused += 1
    J0 = max([1] + [-(-(1 - t) // a) for a, t, _ in S.CONSTRAINTS])
    for j in range(J0, J0 + 26):
        x = S.instantiate(words[0], j)
        for i in range(1, len(words)):
            x = S.T(x)
            if S.instantiate(words[i], j) != x:
                mismatches += 1
                print("MISMATCH trial", trial, "j", j, "step", i, S.show(words[0]))
                break
    steps_ok += len(words) - 1
print("trials 3000, accepted steps", steps_ok, "chains cut by a refused step", refused, "mismatches", mismatches)
