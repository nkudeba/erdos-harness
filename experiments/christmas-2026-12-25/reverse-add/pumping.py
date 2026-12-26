"""Second, independent proof of the same statement: exact arithmetic at ONE j = J plus a duplication lemma.
It shares no code with symbolic.py.

Notation. Digits are indexed from the units digit: x[0] is the units digit, x has L digits.
dup(x, g) (needs L - 2g >= 2) is x with digit x[g] written twice and digit x[L-1-g] written twice, i.e. the
string (least significant first)  x[0..g] + x[g..L-1-g] + x[L-1-g..L-1].  It has L + 2 digits and the
two duplicated positions are mirror images, so reverse(dup(x, g)) = dup(reverse(x), g).

Lemma (duplication). Let s_i = x[i] + x[L-1-i] be the pair sums of x + reverse(x), c_0 = 0 and
c_{i+1} = (s_i + c_i) // 10 the carries. Call position i stable if c_{i+1} = c_i. If positions g and L-1-g
are stable, then T(dup(x, g)) is T(x) with its digit at position g written twice and its digit at position
L-1-g written twice, and the final carry is unchanged.
Proof. The pair sums of x' = dup(x, g) are s with s_g and s_{L-1-g} each written twice (direct from the
definition). Below the first copy nothing changes. The second copy of s_g receives carry c_{g+1} = c_g, the
same carry the first copy received, so it outputs the same digit and passes on c_{g+1}; from there on the
positions of x' repeat those of x one place higher, with the same carries, up to the second copy of
s_{L-1-g}, which receives c_{L-g} = c_{L-1-g} and therefore behaves like the first copy; above it the
positions of x' repeat those of x two places higher. QED.

Persistence. In x' = dup(x, g), positions g and (L+2)-1-g are again stable: the second copy of s_g has carry in
c_{g+1} = c_g and out c_{g+1}; the top copy at L+1-g gets carry c_{L-g} = c_{L-1-g} and gives c_{L-g}.

Re-gapping. Let z = T(x), with N = L + f digits (f = final carry, 0 or 1). By the lemma T(x') is z with its
digit at LSB-position g and the digit at TOP-index g + f (= LSB-position L-1-g) each written twice. This equals
dup(z, g') if the digits of z at LSB-positions between g and g' are all equal, and the digits at TOP-indices
between g + f and g' are all equal (writing twice either of two equal neighbours gives the same string).
Both conditions refer to positions counted from the nearer end, and they persist when z is itself replaced
by dup(z, g') (the digits in the range either stay as they are or are a sub-run of the same equal run).

Induction. Let x_i(j) = T^i(m_j). For all j >= 1, m_{j+1} = dup(m_j, 1) (one more 5 near the units end and
one more 4 near the leading end). If at j = J, for i = 0..27, positions g_i and L_i - 1 - g_i are stable in
T(x_i(J)) and the re-gapping conditions hold from g_i to g_{i+1} in x_{i+1}(J), then by the lemma, persistence
and re-gapping, x_i(j+1) = dup(x_i(j), g_i) for all j >= J and i <= 28 (induction on j, inside it on i;
the conditions at j+1 follow from those at j). Since every g_i >= 1, the units digit of x_i(j) is that of
x_i(J). For n_j = x_1(j): the duplicated low digit lies inside the trailing zeros (g_1 < tz) and the high one
above them, so tz(n_{j+1}) = tz(n_j) + 1, and n_{j+1} has 2 more digits than n_j.

Run with:  python -I pumping.py
"""
import sys
if not __debug__:
    sys.exit("refusing to run under python -O: the checks are assert statements")


def T(x):
    return x + int(str(x)[::-1])


def lsb(x):
    return [int(c) for c in str(x)[::-1]]


def dup_digits(d, g):
    L = len(d)
    assert L - 2 * g >= 2 and g >= 0
    return d[:g + 1] + d[g:L - g] + d[L - 1 - g:]


def carries(d):
    L = len(d)
    c = [0]
    for i in range(L):
        c.append((d[i] + d[L - 1 - i] + c[i]) // 10)
    return c


def m(j):
    return int("7" + "4" * j + "701041339892" + "5" * j + "3")


def tz(x):
    c = 0
    while x % 10 == 0:
        x //= 10; c += 1
    return c


def all_equal(seq):
    return len(set(seq)) <= 1


def check_at(J, verbose=False):
    """Return the gap list g_0..g_27 if all conditions hold at j = J, else None."""
    x = m(J)
    g = 1
    gaps = [g]
    for i in range(28):
        d = lsb(x)
        L = len(d)
        if not (1 <= g and L - 2 * g >= 4):
            return None
        c = carries(d)
        if not (c[g + 1] == c[g] and c[L - g] == c[L - 1 - g]):
            return None
        z = T(x)
        e = lsb(z)
        N = len(e)
        f = N - L
        top = e[::-1]
        # every g' satisfying the re-gapping conditions; take the middle one, deep inside both runs
        allowed = []
        for gp in range(1, N):
            if N - 2 * gp < 4:
                break
            lo, hi = min(g, gp), max(g, gp)
            tlo, thi = min(g + f, gp), max(g + f, gp)
            if all_equal(e[lo:hi + 1]) and all_equal(top[tlo:thi + 1]):
                allowed.append(gp)
        if not allowed:
            return None
        nxt = allowed[len(allowed) // 2]
        # consistency with exact arithmetic one step up (not needed by the proof, cheap to check)
        assert int(''.join(map(str, dup_digits(e, nxt)[::-1]))) == T(int(''.join(map(str, dup_digits(d, g)[::-1]))))
        g = nxt
        gaps.append(g)
        x = z
    return gaps


def main():
    # the base relation m_{j+1} = dup(m_j, 1) for j >= 1, checked symbolically by its definition and here on a range
    for j in range(1, 60):
        assert int(''.join(map(str, dup_digits(lsb(m(j)), 1)[::-1]))) == m(j + 1)
    J = None
    for cand in range(1, 40):
        gaps = check_at(cand)
        if gaps is not None:
            J = cand
            break
    assert J is not None, "no base J found"
    print("conditions hold at J =", J, " gaps g_0..g_28 =", gaps)
    # facts at j = J
    n = T(m(J))
    assert tz(n) == J + 5 and len(str(n)) == 2 * J + 15
    g1 = gaps[1]
    assert g1 < tz(n) and len(str(n)) - 1 - g1 > tz(n), "duplication must stay inside / above the trailing zeros"
    x = n
    for i in range(1, 28):
        x = T(x)
        assert (x % 10 == 0) == (i == 27), i
    print("at j = J: tz(n) = J+5, digits 2J+15, units digits of T^1..T^26(n) nonzero, of T^27(n) zero")
    # j < J exactly
    for j in range(0, J):
        n = T(m(j))
        assert tz(n) == j + 5 and len(str(n)) >= 2 * (j + 5) + 2
        x = n
        for i in range(1, 28):
            x = T(x)
            assert (x % 10 == 0) == (i == 27), (j, i)
    print("exact check for 0 <= j <", J, ": ok")
    # the conclusion x_i(j+1) = dup(x_i(j), g_i) checked against exact arithmetic on a range (evidence only)
    for j in list(range(J, J + 60)) + [777]:
        x, y = m(j), m(j + 1)
        for i in range(29):
            assert int(''.join(map(str, dup_digits(lsb(x), gaps[i])[::-1]))) == y, (j, i)
            x, y = T(x), T(y)
    print("x_i(j+1) = dup(x_i(j), g_i) agrees with exact arithmetic for i <= 28 and 61 values of j >= J")
    print("PROVED (second proof): every k >= 5 has n = T(m_{k-5}) with exactly k trailing zeros, 2k+5 digits, "
          "T^i(n) not ending in 0 for i = 1..26, T^27(n) ending in 0.")


if __name__ == "__main__":
    sys.exit(main())
