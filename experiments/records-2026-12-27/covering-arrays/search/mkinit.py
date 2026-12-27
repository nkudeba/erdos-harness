"""Append an initial new column to a CA file for extls: a copy of column c, plus `shift` (mod q, q prime) on the rows of
the second algebraic block (rows 1+(q^3-1) .. 2(q^3-1)); other rows get the plain copy.
usage: mkinit.py in.txt q c shift out.txt"""
import sys
path, q, c, shift, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
R = [list(map(int, l.split())) for l in open(path) if l.strip() and not l.startswith("#")]
lo, hi = 1 + (q ** 3 - 1), 2 * (q ** 3 - 1)
with open(out, "w") as f:
    f.write(f"# {path} with initial new column = column {c} (+{shift} on rows {lo}..{hi})\n")
    for i, r in enumerate(R):
        z = (r[c] + shift) % q if lo <= i <= hi else r[c]
        f.write(" ".join(map(str, r + [z])) + "\n")
print(len(R), len(R[0]) + 1)
