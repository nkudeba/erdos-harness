# How to build a test problem ("pack") for the compass

## What it is for
We test whether an idea search gets further when proposers see machine feedback. A proposer reads a brief and writes a short Python
recipe `solve(x)`; a frozen ruler scores the certificate it returns. An earlier test failed because every problem had a short complete
answer, found at once. These packs must be REAL problems where nobody knows a short complete answer, scored so that a better idea always
has room to show. Do not build a problem whose complete solution you could write down.

The proposer sees only: `statement` and `output` from task.json, each known method's first docstring line with the share it settles,
and a few instances that nothing settles. Not the ruler's code. So `statement` and `output` must define the scoring exactly.

## Files (look at `packs/q3/` in the scratchpad as an example; do not open anything under `packs-key/`)
`hard/<name>/task.json`:
`{"title", "statement", "output", "train": [three sizes], "held": [two sizes, each larger than every train size], "k": 12, "seconds": 2.0, "max_chars": 4000}`
`hard/<name>/ruler.py`:
- `instances(size, seed, k)`: k different instances "of that size". The same seed gives the same list; another seed gives mostly other
  instances; at the largest train size, asking for 4k must give at least 3k different ones. Draw the hard instances, the ones where the
  known methods leave room, not ones they settle.
- `check(x, out)`: exact, returns a number in [0, 1]. 0 for anything malformed or invalid. On a graded scale, 0 at or below a trivial
  level, so that answers needing no idea score 0 (the gate tries the instance itself, its numbers, and lists like `[v]`, `[v, v]`,
  `[v // 2, v - v // 2]`, `[0]`, `[1, 1, 1]`). 1 is a valid certificate for an existence problem, or a bound nobody reaches for a graded one.
  Changing one number in a good certificate must lower the mark on at least some copies (the gate checks). Never trust a number inside
  the certificate that check can recompute. Aim for under 0.5 s at the largest held size; the measurement calls it hundreds of times.
- `decoys(size, seed, k)`: optional; inputs of the same shape that have no certificate.
`hard/<name>/known/01-<short>.py`, `02-<short>.py` (a third if natural): methods from the literature, weakest first, each a docstring
whose first line says what it is and where it comes from, then `solve(x)`. Faithful, competent implementations, not crippled ones: a
proposer who rewrites a known method well must gain nothing. Each must finish within `seconds` of CPU at every size, held sizes included.

Allowed imports, for ruler and recipes alike: array, bisect, collections, dataclasses, decimal, fractions, functools, heapq, itertools,
json, math, operator, pysat, random, re, statistics, string, time, typing. No numpy. No files, no printing.

## Requirements
- The strongest known method leaves a mean of at least 0.3 unsettled (1 minus the best mark, averaged per size) at EVERY train and held
  size. Hadamard: at least 0.2.
- Brute force and a SAT solver (pysat is allowed to recipes) must be hopeless at the held sizes within `seconds`.
- A certificate stays under about 2 MB of JSON at the largest held size.
- The scale is natural and stated in `output` as a formula. 1 must be beyond the best values known in the literature for nearly every
  instance (graded packs).

## Gate (must say "ok": true)
    bash /tmp/claude/s/760684620075/scratchpad/bin/w.sh pg.sh hard/<name>
It runs the frozen compass gate in WSL and prints problems, notes, each known method's mean mark by size and the leftover by size. It
takes one to ten minutes: give the Bash call timeout 600000, or run it in the background if it may take longer. Also time `check` yourself
at the largest held size on a known method's certificate (run Python in WSL: `wsl -- python3 file.py`, using a /mnt/c/... path).

## Do not
- Do not write a strong method anywhere under `hard/`. Put what you know in `hard-key/<name>/notes.md`: the stronger methods in the
  literature, what the best known values look like at these sizes, and anything a reviewer should know.
- Do not read anything under `packs-key/`, `benchmarks/timesplit/`, or any transcript. Do not change anything in the harness repository.
  Work only in the scratchpad's `hard/` and `hard-key/`, plus a scratch folder of your own.

## Report (under 400 words)
For each pack: gate ok or not; each known method's mean mark by size; leftover by size; check time at the largest held size; your
estimate of what a strong proposer reaches in one try; anything doubtful.
