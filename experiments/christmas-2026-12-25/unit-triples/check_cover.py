"""Independent checker: a file of triples (three integers per line) is a family of pairwise disjoint sets {x<y<z}
of integers >= START with 1/y + 1/z = 1/x (checked as y*z == x*(y+z), exact integers), whose union contains
every integer in [START, N].  Prints PASS or FAIL with the reason; exit code 0 only on PASS.
Usage: python3 check_cover.py FILE N [START=4]   (selftest: python3 check_cover.py --selftest)"""
import sys

if not __debug__:  # explicit checks below do not use assert, but refuse -O anyway so nobody relies on it
    print('FAIL: refuse to run under python -O'); sys.exit(2)


def check(lines, N, start):
    if not (isinstance(N, int) and isinstance(start, int)) or start < 1 or N < start:
        return False, f'bad settings N={N} start={start}'
    seen = {}
    count = 0
    for k, line in enumerate(lines, 1):
        parts = line.split()
        if not parts:
            continue
        if len(parts) != 3:
            return False, f'line {k}: expected 3 integers'
        try:
            v = sorted(int(p) for p in parts)
        except ValueError:
            return False, f'line {k}: not integers'
        x, y, z = v
        if not (start <= x < y < z):
            return False, f'line {k}: need {start} <= x < y < z, got {v}'
        if y * z != x * (y + z):
            return False, f'line {k}: 1/{y}+1/{z} != 1/{x}'
        for e in v:
            if e in seen:
                return False, f'line {k}: element {e} already used on line {seen[e]}'
            seen[e] = k
        count += 1
    if count < 1:
        return False, 'no triples'
    for n in range(start, N + 1):
        if n not in seen:
            return False, f'{n} not covered'
    return True, f'{count} disjoint triples cover [{start},{N}]; largest element {max(seen)}'


def selftest():
    good = ['4 5 20', '6 10 15', '7 8 56', '9 12 36']
    # covers 4..10? 4,5,6,7,8,9,10 yes; 11 not.
    cases = [
        (good, 10, 4, True),
        (good, 11, 4, False),               # 11 missing
        (good[:-1], 10, 4, False),          # 9 missing
        (good + ['4 6 12'], 10, 4, False),  # 4 reused
        (['4 5 21'] + good[1:], 10, 4, False),  # wrong equation
        (['3 4 12', '5 6 30', '7 8 56', '9 10 90'], 10, 4, False),  # element below start
        (['4 4 2'], 4, 4, False),           # degenerate / below start
        ([], 3, 4, False),                  # bad settings
        (['-4 -5 -20'] + good[1:], 10, 4, False),  # negative units forging 1/x
        (['4 5 20 7'], 4, 4, False),
    ]
    ok = True
    for lines, N, s, want in cases:
        got, why = check(lines, N, s)
        if got != want:
            ok = False
            print('SELFTEST MISMATCH', lines, N, s, want, got, why)
    print('selftest', 'ok' if ok else 'FAILED')
    return ok


if __name__ == '__main__':
    if sys.argv[1:2] == ['--selftest']:
        sys.exit(0 if selftest() else 1)
    path, N = sys.argv[1], int(sys.argv[2])
    start = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    with open(path) as fh:
        ok, why = check(fh.read().splitlines(), N, start)
    print(('PASS: ' if ok else 'FAIL: ') + why)
    sys.exit(0 if ok else 1)
