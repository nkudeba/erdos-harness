# Christmas 2026 improvement loop

Operator's direction (2026-12-25, 03:00 Toronto): find things to improve in the harness, which should serve hard problems in
math, logic and science beyond Erdos; let LLM judges find the next improvements; judge the judges; look in new places for
evidence; try harder problems; keep going until the end of Christmas Day (midnight Toronto).

Rules in force:
- Usage never above 90% of the 5-hour limit. Check it before every batch of agents.
- `docs/improvement-loop.md` rules hold: predictions before launches, quarantine of time-split dev and test, the honesty
  gates are not weakened, every outcome recorded including failures.
- Work stays on branch `harness-loop`. Nothing is pushed.
- Machine: Windows 11 plus WSL Ubuntu 22.04, 12 threads. No `claude` on PATH and no Lean at the start, so model work is done
  by Claude Code subagents (Opus 5.6), which is a model switch from every earlier run.

## Timeline
- 03:02 start. 5-hour window at 2%, weekly at 24%.
- 03:05 six judges launched: generality, judges, ideas, evidence, red team, target scout. Reports: `judges/r1-*.md`.
- 03:14 `r1-judges.md`: the claim ledger could promote unsupported claims. All reproductions confirmed on the real functions.
  - Fixed in `harness.py`, 18 regression tests in `tests/test_claim_status.py`, old suites still pass in WSL (253):
    - F1 an accepted refutation of a lemma validated everything resting on it;
    - F2 judges were shown a REFUTED claim as given;
    - F3 a narrowed repair lifted proofs that used the stronger lemma (`lemma_seen`, `changed_lemmas`, one re-judge);
    - F4 citations: ranges, "Claim 2", other notebooks, text after an inner end mark, a `USES:` line;
    - F5 a rejection with one LaTeX backslash was lost, or read as an acceptance; self-contradicting verdicts;
    - F9 literature demotions were undone, and the settle-track final skipped the literature check;
    - F10 repairs were written and judged without their lemmas; F13 "f(n) <= 3" equalled the refuted "f(n) < 3".
  - Open: F6 (the prompts tell judges the proof passed), F7 (adversary adds 1 catch in 90), F8 (repeated looks), F11, F12.
  - Not known: whether past ledgers are affected. `runs/` is on the Mac. Re-resolve them there.
- 03:20 `r1-ideas.md`: 5 of 1,389 claims were rated significance 2 or more, and one of those was already known.
- 03:22 `evolve.py` written (7 tests): evolves programs `build(n)`; frozen scorer in its own process, held-out sizes never shown, every
  submission counted. No task has been run with it yet. Idea from `r1-ideas.md` mechanism 2.
- 03:24 `r1-redteam.md`: eight confirmed soundness gaps, no sign that a past result is wrong, and no script containment off macOS.
  - Delegated: fixer agent (owns harness.py, audit.py, long_compute.py and their tests; gates may only get STRICTER) and jail agent (owns
    the new `jail.py` and `tests/test_jail.py`; does not touch harness.py, I wire it in).
  - Anything that needs real Lean stays marked unconfirmed until Lean is installed. The operator was asked at 03:05 and has not answered.

### Working notes for whoever resumes this loop
- WSL test copy: `~/hw`; `bash ~/wsltest.sh tests.test_x ...` syncs the tree there and runs the modules. Windows `python` is a .bat shim: no
  multi-line `-c`. Set PYTHONUTF8=1.
- Not installed anywhere: Lean, pysat, scipy. WSL also lacks numpy, sympy and pip. Installing waits for the operator's yes.
- Queue: (1) read generality, evidence and targets reports when they land; (2) wire the jail into `sandbox_prefix`; (3) judge calibration pilot
  (r1-judges.md section 4: 20 bases, tell check, decision rule written first); (4) anchor test of the significance scale (r1-ideas.md 4);
  (5) first evolve task, evolve against one-shot with equal proposals; (6) attack the scout's top targets; (7) round-2 judges on the new code.
