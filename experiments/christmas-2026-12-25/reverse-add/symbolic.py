"""Symbolic reverse-and-add on digit words with runs whose lengths grow with j.

Proves, for the family m_j = 7 4^j 701041339892 5^j 3 (digits written most significant first):
  n_j = T(m_j) ends in exactly j+5 zeros, has at least 2(j+5)+2 digits,
  T^i(n_j) does not end in 0 for i = 1..26, and T^27(n_j) ends in 0,
for every j >= J0 (J0 is computed below from the side conditions), and checks 0 <= j < J0 by exact
integer arithmetic. T(x) = x + reverse(x) in base 10.

A word is a list of tokens, most significant first:
  ('f', d)          one digit d
  ('r', d, a, t)    the digit d repeated a*j + t times (a >= 1)
Positions and lengths are linear forms (a, t) meaning a*j + t. Every inequality between forms that the
computation relies on is recorded in CONSTRAINTS as "a*j + t >= 1"; J0 is the least j satisfying all of them.

Carry lemma used for runs: in a stretch of positions whose pair sums all equal c, with incoming carry e,
the outgoing carry of each position equals e when (e = 0 and c <= 9) or (e = 1 and c >= 9); then every
digit in the stretch is (c + e) mod 10. Otherwise the first position flips the carry to e' = 1 - e and the
rest of the stretch is in the stable case with e'. (Pair sums lie in 0..18, so c+e <= 19.)

Run with:  python -I symbolic.py
"""
import sys
if not __debug__:
    sys.exit("refusing to run under python -O: the checks are assert statements")
from math import ceil

CONSTRAINTS = []          # list of (a, t, why): require a*j + t >= 1


def need(a, t, why):
    """Record the side condition a*j + t >= 1."""
    if a == 0:
        assert t >= 1, ("constant condition fails", t, why)
        return
    assert a > 0, (a, t, why)
    CONSTRAINTS.append((a, t, why))


def tok_len(tok):
    return (0, 1) if tok[0] == 'f' else (tok[2], tok[3])


def add(p, q):
    return (p[0] + q[0], p[1] + q[1])


def sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def segments(word_lsb):
    """[(start, end, token)] with linear-form positions, least significant first."""
    out, pos = [], (0, 0)
    for tok in word_lsb:
        end = add(pos, tok_len(tok))
        out.append((pos, end, tok))
        pos = end
    return out, pos


def digit_at(segs, start, end):
    """Digit of the token covering the stretch [start, end); the stretch lies inside one token."""
    for s, e, tok in segs:
        if s <= start and end <= e:        # lexicographic order of forms = order for large j
            if tok[0] == 'f':
                assert sub(end, start) == (0, 1), "a one-digit token cannot cover a longer stretch"
            return tok[1]
    raise AssertionError("no token covers the stretch")


def T_word(word):
    """Symbolic T on a word (most significant first). Returns the new word, most significant first."""
    assert word[0][1] != 0, "leading digit must be nonzero"
    x_lsb = word[::-1]          # x, least significant first
    r_lsb = word[:]             # reverse(x) as a digit string of the same length, least significant first
    sx, L = segments(x_lsb)
    sr, L2 = segments(r_lsb)
    assert L == L2
    bps = sorted({p for s, e, _ in sx + sr for p in (s, e)})
    for p, q in zip(bps, bps[1:]):
        need(q[0] - p[0], q[1] - p[1], "breakpoint order")      # q - p >= 1 at this j
    # pair sums, least significant first, as fixed sums or runs of a constant sum
    sums = []
    for p, q in zip(bps, bps[1:]):
        ln = sub(q, p)
        if ln[0] == 0:
            for k in range(ln[1]):
                a, b = (p[0], p[1] + k), (p[0], p[1] + k + 1)
                sums.append(('f', digit_at(sx, a, b) + digit_at(sr, a, b)))
        else:
            sums.append(('r', digit_at(sx, p, q) + digit_at(sr, p, q), ln[0], ln[1]))
    # carries, least significant first
    out, e = [], 0
    for tok in sums:
        if tok[0] == 'f':
            v = tok[1] + e
            out.append(('f', v % 10)); e = v // 10
        else:
            c, a, t = tok[1], tok[2], tok[3]
            if not ((e == 0 and c <= 9) or (e == 1 and c >= 9)):
                v = c + e
                out.append(('f', v % 10)); e = v // 10
                t -= 1
                assert (e == 0 and c <= 9) or (e == 1 and c >= 9)
            need(a, t, "run length after peeling")
            out.append(('r', (c + e) % 10, a, t))
    if e:
        out.append(('f', 1))
    return normalize(out[::-1])


def normalize(word):
    """Merge neighbouring tokens with the same digit when at least one is a run."""
    res = []
    for tok in word:
        if res and res[-1][1] == tok[1] and (res[-1][0] == 'r' or tok[0] == 'r'):
            prev = res.pop()
            la, lt = add(tok_len(prev), tok_len(tok))
            res.append(('r', tok[1], la, lt))
        else:
            res.append(tok)
    return res


def trailing_zeros(word):
    z = (0, 0)
    for tok in word[::-1]:
        if tok[1] != 0:
            return z
        z = add(z, tok_len(tok))
    raise AssertionError("word is all zeros")


def length(word):
    L = (0, 0)
    for tok in word:
        L = add(L, tok_len(tok))
    return L


def instantiate(word, j):
    s = []
    for tok in word:
        if tok[0] == 'f':
            s.append(str(tok[1]))
        else:
            n = tok[2] * j + tok[3]
            assert n >= 1
            s.append(str(tok[1]) * n)
    return int(''.join(s))


def show(word):
    parts = []
    for tok in word:
        if tok[0] == 'f':
            parts.append(str(tok[1]))
        else:
            parts.append(" %d^(%s) " % (tok[1], ("j" if tok[2] == 1 else "%dj" % tok[2]) +
                                        ("" if tok[3] == 0 else "%+d" % tok[3])))
    return ''.join(parts).strip()


def T(x):
    return x + int(str(x)[::-1])


def tz(x):
    c = 0
    while x % 10 == 0:
        x //= 10; c += 1
    return c


def main():
    m_word = [('f', 7), ('r', 4, 1, 0)] + [('f', int(c)) for c in "701041339892"] + [('r', 5, 1, 0), ('f', 3)]
    # j >= 1 so that the runs of m_j are nonempty
    need(1, 0, "runs of m_j nonempty")
    words = [m_word]
    for i in range(28):
        words.append(T_word(words[-1]))
    # words[i] = T^i(m_j); n_j = words[1]; T^i(n_j) = words[i+1]
    n_word = words[1]
    k = trailing_zeros(n_word)
    L = length(n_word)
    print("n_j = T(m_j) =", show(n_word))
    print("trailing zeros of n_j: %d*j%+d" % k, " digits of n_j: %d*j%+d" % L)
    assert k == (1, 5), k
    # digits >= 2k+2  <=>  (L_a - 2) j + (L_t - 12) >= 0
    need(L[0] - 2, L[1] - 12 + 1, "digits >= 2k+2")
    for i in range(1, 28):
        w = words[i + 1]
        last = w[-1][1]
        print("T^%-2d(n_j) last digit %d   %s" % (i, last, show(w)))
        if i <= 26:
            assert last != 0, ("trailing zero too early", i)
        else:
            assert last == 0, "T^27(n_j) should end in 0"
    J0 = 1
    for a, t, why in CONSTRAINTS:
        J0 = max(J0, ceil((1 - t) / a))
    print("side conditions:", len(CONSTRAINTS), " all hold for every j >=", J0)
    # sanity: the conditions really hold at J0 (they are monotone in j since a > 0)
    assert all(a * J0 + t >= 1 for a, t, _ in CONSTRAINTS)
    # small j by exact arithmetic (j = 0 gives the base witness, k = 5)
    for j in range(0, J0):
        m = int("7" + "4" * j + "701041339892" + "5" * j + "3")
        n = T(m)
        assert tz(n) == j + 5 and len(str(n)) >= 2 * (j + 5) + 2
        x = n
        for i in range(1, 28):
            x = T(x)
            assert (x % 10 == 0) == (i == 27), (j, i)
    print("exact check of 0 <= j <", J0, ": ok")
    # cross-check of the symbolic words against exact arithmetic (evidence that the code is right,
    # not part of the proof)
    checks = list(range(J0, J0 + 120)) + [500, 1000, 2026]
    for j in checks:
        x = int("7" + "4" * j + "701041339892" + "5" * j + "3")
        for i in range(29):
            assert instantiate(words[i], j) == x, (j, i)
            x = T(x)
    print("symbolic words agree with exact T^i(m_j), i <= 28, for", len(checks), "values of j from", J0, "to", checks[-1])
    print("PROVED: for every k >= 5 there is n = T(m) with exactly k trailing zeros, >= 2k+2 digits, "
          "T^i(n) not ending in 0 for i = 1..26 and T^27(n) ending in 0.")


if __name__ == "__main__":
    sys.exit(main())
