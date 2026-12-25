"""Compare `audit.lean_spans` with Lean's own lexer on random texts. Needs `lean` on PATH, not Mathlib.

    python3 tests/lean/compare_lexer.py [seed] [texts]

Every text gate reads Lean through `lean_spans`, so a place where the two differ can hide a `sorry`. This found one on its
first day (2026-12-25): after `λ` or the `¹` of `f⁻¹`, which are letters to Python only, `r"\\"` is a whole string to Lean.
Texts that `lexical_traps` refuses are skipped, and so is what follows Lean's first error: such a file never compiles."""
import random, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import audit as A

PIECES = ["/-", "-/", "--", "/--", "/-!", "\n", "\n", " ", " ", '"', '"', "'", "'a'", "'\"'", "'\\''", "'\\n'", "\\", "«", "»",
          'r"', 'r#"', "#", 's!"', "{", "}", "(", ")", "/", "-", "<", "<-", "|", "a", "x'", "h1", "sorry", "axiom", "by", ":=",
          "exact", "«a b»", '"a"', '"\\""', '"--"', '"/-"', '"-/"', "0", "1.5", "f.1", "·", "∀", "λ", "λ", "α", "`x", "``x", "$",
          "%", "@", "\t", "/-a-/", "-- c\n", "/-- d -/", "é", "\u2028", "⁻¹", "¹", "²", "Σ", "Π", "Ж", "中", "₁", "ℕ", "𝓝", "ª",
          "!", "?", ".", 'r"\\"', 'r"']


def classes(text: str, line: str) -> tuple[bytearray, int]:
    """Each byte's class as Lean reads it (c comment or space, s string, t other), and where Lean stopped."""
    b = text.encode()
    out, pos = bytearray(b"c" * len(b)), 0
    for kind, *at in (t.split() for t in line.split(" | ") if t.strip()):
        if kind == "error":
            return out, int(at[0])
        x, y = map(int, at)
        out[x:y] = {"doc": b"c", "string": b"s"}.get(kind, b"t") * (y - x)
    return out, len(b)


def main() -> int:
    seed, n = (int(a) for a in (sys.argv[1:] + ["0", "5000"][len(sys.argv) - 1:]))
    rng, texts = random.Random(seed), []
    while len(texts) < n:
        s = "".join(rng.choice(PIECES) for _ in range(rng.randint(1, 14)))
        if not A.lexical_traps(s):
            texts.append(s)
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "texts"
        f.write_bytes("\x01".join(texts).encode())
        r = subprocess.run(["lean", "--run", str(HERE / "lex.lean"), str(f)], capture_output=True)
    lines = r.stdout.decode().split("\n")
    if r.returncode or len(lines) < n:
        sys.exit("Lean failed: " + (r.stderr + r.stdout).decode()[:2000])
    differ = []
    for s, line in zip(texts, lines):
        b, (lean, stop) = s.encode(), classes(s, line)
        mine = bytearray(b"t" * len(b))
        for kind, x, y in A.lean_spans(s):
            x, y = len(s[:x].encode()), len(s[:y].encode())
            mine[x:y] = {"comment": b"c", "string": b"s"}.get(kind, b"t") * (y - x)
        # spaces have no class, and the `r` before a raw string may count as part of it or not
        if any(lean[i] != mine[i] for i in range(min(stop, len(b))) if not chr(b[i]).isspace() and b[i:i + 1] != b"r"):
            differ.append(s)
    print(f"seed {seed}: {n} texts, {len(differ)} read differently")
    for s in sorted(differ, key=len)[:10]:
        print("  ", repr(s))
    return bool(differ)


if __name__ == "__main__":
    sys.exit(main())
