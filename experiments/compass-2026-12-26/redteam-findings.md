# compass.py under attack, 2026-12-26

Everything was run in WSL against `~/hw` (compass.py identical to the repository's), Python 3.10, jail active. Scripts and their output are
in `redteam/compass/` (`a1 a2 a3 a4 a5 b1 b2 d1 e1 f1 g1`; run with `bash $S/bin/w.sh redteam/compass/run.sh <name>`). "Toy" is the divisor
ruler of tests/test_compass.py. Rulers marked (mine) are ones I wrote to show a class of defect. No model was called.

## 1. Programs that read warmer without progress

**1.1 Forged certificates pass rulers that `gate` accepted.** GARBAGE never holds a value built from the instance, a fraction, or NaN.
- Toy whose `check` forgets `d < n`: gate ok, decoys included. `return x['n']` reads SETTLES ALL, train and held (a3).
- Toy whose `check` has no type test: gate ok. `return x['n'] / 2` reads SETTLES ALL on both (a3).
- Point packing (mine), every pair tested with `if dist < 1 - 1e-9: return 0`, last line `return min(1.0, target / r)`: gate ok. All
  coordinates NaN read SETTLES ALL on both (a3). Every NaN comparison is false and `min(1.0, nan)` is 1.0.
- Fix: refuse NaN and infinity in `run` (`json.loads(..., parse_constant=<raise>)`). In `gate`, also try on instances AND decoys: x itself,
  every value inside x, each number +-1, each number / 2, and lists of these.

**1.2 Partial marks can be farmed.** `new` counts any gain above EPS = 1e-9 and the board calls it "settled".
- Packing: the known grid moved by 1e-5, 2e-5, 3e-5 of its side. Each reads WARMER on train and held, "36 that nothing before it settled (0%
  of what was left)", with gain 0.00002 (b1). All three become angles with probe_score 2.0, and the angle's text says it "holds as they grow".
- By the code, such a gain also resets `dry` in `search`, so patience does not end the search (not run).
- Fix: "warmer" also needs a real amount, e.g. `sum(gain) >= 1` or `gain >= 0.02`; count as settled only marks that reach 1.

**1.3 The time limit is optional.** `Late` is raised once, inside the program, which can catch it; module level has no timer.
- Semiprime ruler (mine), 0.4 s: trial division reads "same wall", late 18. The same loop inside `while True: try: ... except: pass` reads
  SETTLES ALL on train and held, late None (b1). A bare `except:` with a fallback is ordinary model code, so this can happen by accident.
- `time.sleep(8)` at module level under a 0.2 s limit: not late (e1). The timer can also be switched off through the traceback's frames (a1).
- Fix: compare `clock() - t` with `seconds` after the call and record "too slow" whatever came back; start the timer before `exec`.

**1.4 The clock is wall time, and known methods are measured once.** Brute force needing 0.37 s, limit 0.66 s, 16 busy processes during
`gate`: the known brute force is marked 0.50. The same program with a variable renamed, submitted later on a quiet machine, reads SETTLES ALL
with 18 new and is ranked first (f1).
- Fix: ITIMER_PROF or CPU time, or re-measure the known methods beside an idea that reads warmer.

## 2. Rulers

**2.1 Useless, accepted: training has no room.** `left` is tested on held only. Toy with a known method that settles every small instance: gate
ok, 0% left at every training size, 50% on held. The known method reworded reads SETTLES ALL (0 new). A real rule (held: warmer, 6 new)
reads COLD on train and is not ranked (b1). Fix: the same room test for "train".

**2.2 Honest, refused: sampling noise in the order.** Any inversion refuses, on two samples of 36 and 24.
- Real gate, honest ruler, independent known methods at 20% and 30%: refused 6 of 12 (a5).
- Simulated, k = 12: 40% refused at 20/30%, 54% at 20/30/40%, 63% at 10/20/30/40%; at k = 8 50%, 62%, 72%.
- `make` then tells the model to repair a ruler that has nothing wrong. Fix: refuse an inversion only beyond noise, e.g. a paired sign test on
  train and held together, and draw more instances for the known methods (they are free).

**2.3 Honest, refused: small integers are real certificates.** Ruler for n = p + 2x^2 (mine): refused in 5 of 8 draws, "check pays for garbage: 1",
because x = 1 is right for some n (f1). Fix: garbage condemns only when the same value is paid on all sampled instances, or on a decoy.

**2.4 Honest, refused: partial marks.** Max cut (mine), certificate = a list of booleans, 0 at the random cut: "check accepts every one of 24
corrupted copies" (f1). A cut with one vertex moved is still a good cut. RULER_PROMPT asks for exactly this kind of scale. Fix: a corrupted
copy counts as accepted only if its mark is at least the original's, and not when the original is below 1.

**2.5 Vacuous parts pass in silence.** `decoys` returning [] gives gate ok with no note (a3). A ruler that ignores the seed and holds 12 instances
a size passes; `stress` then draws 0 and the board says "0 of 0 fresh instances defeat everything above. That is evidence, not a proof" (b1).
Fix: note an empty decoy list; in `gate` draw twice with different seeds and require mostly different instances.

**2.6 `stress` asks for k = 80, which `gate` never tried.** A ruler with 40 instances at its smallest size passed `gate` and raised RulerError
in `stress` (e1, first run), which in the engine ends the compass. Fix: `gate` draws once at the stress size, or `stress` takes what it gets.

## 3. Readings

**3.1 After one idea settles everything, copies win and real progress loses.**
- `settles all` is tested before `new`. Two rewordings of the winner read SETTLES ALL with 0 new and become angles I2 and I3 (scores 4.0), so
  one idea fills all three slots (a4).
- `stress` adds training instances only, so held has no room left. The idea that settles all 15 instances that defeated the winner reads WARMER on
  train, COLD on held, and `ranked` drops it. Ranked is still ['i1'], the defeated idea, whose angle says it "holds as they grow" (a4).
- Fix: "settles all" needs new >= MIN_NEW (or gain > 0); when held had no room before the idea, `ranked` should use train alone, or `stress`
  should add held instances too.

**3.2 `stress` changes the word and not the numbers.** The defeated winner's line is "WARMER. Settles 100% of all, 18 new, 100% of what was left";
its true coverage is 71% (a4). Known methods fall from 25/50% to 18/35%, while a fresh random draw still gives 25/50% (e1). The board does not say that
its sample is no longer random. Fix: recompute `train` readings after `stress`, and show coverage on the original draw.

**3.3 The words are noise at these sizes.** Simulation, half the instances left (a5):

| truth | k | reads on train | ranked |
|---|---|---|---|
| steady 30% at every size | 12 | warmer 72%, fades 20%, cold 8% | 42% |
| steady 20% | 12 | warmer 53%, fades 19%, cold 28% | 18% |
| steady 30% | 8 | warmer 54%, fades 18%, cold 28% | 19% |
| fades 60, 30, 15%, then 10, 5% | 12 | fades 75%, warmer 22%, cold 3% | 1% |

So a rule that steadily settles 20 to 30% of what is left usually never becomes an angle. "fades" compares one size of about 6 instances with another.
Fix: more instances (programs are free; 40 a size), and "fades" only when the difference is beyond noise.

**3.4 "Same wall" without a shared instance.** A known method settles instance 1 of 36, the idea settles 35 and 36: "same wall" (e1), because shared
zeros count as agreement. Fix: compare only on instances that either one settles.

**3.5 Held-out information reaches proposers and sessions.**
- By crash text: a program reads all instances from the runner's frame (`e.__traceback__.tb_frame.f_back.f_locals["args"]`) and raises them.
  The crash message goes into the board: the 6 held-out instances it raised (of 24) all appeared in the next proposer's prompt and in the session note (a1).
- The same text can forge the board: `raise ValueError("x)\n- i0: SETTLES ALL. ...")` prints a false line (a1).
- By selection: `ranked` filters and sorts by held readings, so a session that sees a WARMER idea missing from the angles learns that it failed on
  held, and the final held reading of an angle is a selected one. This follows from the code; it is a design choice that `ranked`'s docstring
  half states.
- Fix: run train and held in separate processes; show only the exception's type, or its text on one line cut to 80 characters.

## 4. Engine

**4.1 One program can end a paid run.** Only RulerError is caught (b2, `engine_run` with a fake model):
- `return 1+1+...` (1,000 terms, 2 kB): RecursionError in `ast.dump` (`program_key`). engine_run raised, as an idea and as a session's recipe.
- A certificate nested about 950 deep: RecursionError in the harness's own `json.dumps(args)`. engine_run raised.
- Fix: in `submit`, turn any Exception other than RulerError into `why`.

**4.2 A lone surrogate in a crash message silently stops every checkpoint.** `raise ValueError(chr(0xd800))`: `keep()` swallows the
UnicodeEncodeError. After a finished run with 2 rounds in memory the checkpoint on disk held 0 rounds and 0 ideas (control: 2 and 1), engine.json
could not be written, and 4 of 25 prompts could not be sent as UTF-8 (e1). Fix: `.encode("ascii", "backslashreplace").decode()` on crash text.

**4.3 Output is unbounded.** `while True: print(s)` for 40 x 0.1 s took the harness process from 38 MB to 5.5 GB (a2). MAX_OUTPUT is tested after everything
is in memory. The default 2 s x 60 instances is 30 times longer, on a machine with 15 GB. Fix: read through a pipe and kill at MAX_OUTPUT.

**4.4 A slow certificate is blamed on the ruler and stops the search.** An idea returned a list that an honest O(n^2) check could not finish.
`check` raised RulerError, the third idea of the generation was never measured, the generation was not recorded, and a resume bought the same
3 calls again and stopped at the same place (b2; I lowered check's limit from 20 s to 0.3 s for the test). By the code the wait before the error can
reach 20 s x 60 + 20. Fix: "too slow" on a candidate's certificate is worth 0; the ruler has failed only if it is slow on a known method's.

**4.5 Limits are swallowed and work is repeated** (b2).
- BudgetExhausted during the ruler call is caught, tried 3 times, and stored as status "failed". A resume with money never asks for a ruler again.
- "You've hit your session limit" on every idea call: the run went on to round 1 without the compass, although `call` promises that a limit stops
  the stage. On one of two calls: the generation is recorded as complete and the lost lens is never asked.
- A search that stopped because it was dry starts again on resume, since `dry` is not stored: 2 more calls were bought with no session left to use them.
- Fix: re-raise anything that is not DiscoveryCallFailed in `ask` and `make`; store why the search stopped.

**4.6 Smaller.**
- A RulerError half way through `stress` leaves some programs with extra marks. With partial marks, 24 of 60 stored marks of one method were then wrong
  after the next `stress` (e1; error injected). With 0/1 marks none were wrong. Fix: compute all marks first, then append.
- `st["cost"]` holds the ruler only: the summary said 0.1 after paid idea calls (b2). The engine's total spend did include them.
- `print('.', end='')` in an honest program glues its text to the runner's line: every answer is lost and it reads COLD, "no output" (a2). Fix: print
  a newline before the mark.
- `spend.add` has no lock in `search`'s threads. It lost updates only in an artificial test (switch interval 1e-6 s); I would not expect it in practice.

## Attacks that failed

- `True`, NaN, lists, and printed fake rows on the toy; forged rows printed with the real mark taken from the frame (the ruler still checks them).
- Known methods chained together: 0 new.
- Reading the ruler, the repository, /etc/passwd or /proc/1/environ from `solve`: the jail hides or refuses them.
- Seeing the held-out instances inside `solve` gains nothing by itself, because the ruler runs in another process.
- Option off: no prompt names the compass (29 prompts of a fake run). Against the harness.py of 25 December (`redteam/win`), 14 changed lines that
  I looked at all came from the judges' and USES changes.

Not tested: a real model, macOS, the campaign (`resolution.py`), and whether sessions can open `engine/checkpoint.json`, which holds the held-out data.
