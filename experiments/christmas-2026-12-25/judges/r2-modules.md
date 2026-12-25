# Review, round 2: `evolve.py`, `laws.py` and the build scheduler in `resolution.py`

Reviewed 2026-12-25, 04:05 to 04:40, starting from commit `aa94695`. `evolve.py` and `laws.py` did not change while I worked. `harness.py` did:
`f5caa65` wired in `jail.py` at 04:16, so I ran the sandbox test before and after. Scheduler line numbers are from the
working copy at 04:35. No repository file was changed except this one.

**Labels.** *Ran*: I ran the repository's code on the input shown, and the output is copied. *Simulated*: the real `laws.init`,
`score.py` and `judge`, with only the subprocess layer skipped. *Reasoned*: read in the code, not run.

Scripts: `C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\r2-modules` (named in brackets below).

## 1. False-report rate on data with no law

[`sim.py`] 300 trials a cell, at 10, 20 and 50 points, with 40% held out. The proposer sees only the fitting table and submits 16 generic
fits: polynomials of degree 4 to 8, harmonics with and without a trend, offset power and exponential, a Gaussian process, last value,
median, damped trend. **A** is the shipped rule: one arm, and the best on training is judged. **B** gives each fit its own arm and counts a report from any of them.

| data | trials | A: one arm | B: any of 16 arms |
|---|---|---|---|
| noise, random walk, walk plus noise, AR(1) (6 generators) | 5,400 | **1 (0.02%)** | 35 (0.6%) |
| smooth random curve plus noise (2 generators) | 1,800 | 6 (0.3%) | 106 (5.9%), worst cell 19% |
| smooth random curve, exact values | 900 | 45 (5.0%), worst cell 7.3% | 415 (46%), worst cell 58% |

Noise and random walks do not fool the tool, even with 4 held-out points and an undeclared noise level. The low rate in column A
comes partly from a defect: the training winner is nearly always an overfit that extrapolates badly (finding 2).

The next table has **one** submission a data set, 40 points, 300 trials a row [`sim2.py`, `sim3.py`]. In the first seven rows the null family is the truth.

| data | submitted law | reported | with the fixes of 3 to 5 |
|---|---|---|---|
| round(20 + noise 0.35), counts with no trend | the median | **72%** | 0% |
| round(20 + noise 1) | the median | 19% | 0% |
| round(line + noise 0.2) | the tool's own fitted line, rounded | **47%** | 0% |
| round(line + noise 1) | the same | 5.7% | 0% |
| round(a x^b) | the tool's own power fit, rounded | 13% | 0% |
| exact quadratic in the year, 1980 to 2019 | a least-squares quadratic | **100%** | 0% |
| cubic in the year plus noise 0.1 (declared) | a least-squares cubic | 10% | 0% |
| a + b log x plus noise 0.02 (declared) | a fitted a + b x^c | **98%** | 0% |
| a + b x^c, exact / with noise 0.05 (declared) | the same form, fitted | 18% / 32% | 0% / 0% |
| quartic plus noise 0.05 (declared) | a least-squares quartic | 3.7% | 3.3% |
| line plus a seasonal cycle, noise 0.3 (declared) | line plus one fitted harmonic | 77% | 76% |

Whether the last four rows are false reports is a judgement: they are smooth fits outside the null list, not mechanisms.
The 95% interval for 0 of 300 is 0 to 1.3%.

**The blind test's "0 of 3 false reports" carries no information.** Each no-law set got one submission, and each one said "nothing beyond a smooth
fit". Nobody tried to overfit. Even taken at face value, 0 of 3 allows a rate up to 63%.

## 2. Findings, in the order I would fix them

### 1. HIGH. On Windows a program can read the held-out answers. Ran.
`evolve.py:167` (static screen), `evolve.py:187` (run). The screen reads text line by line, so `random._os` and `if 1: import os` pass it. The
answers are in `<dir>/score.py`, `task.json` and `data.json`. The data below is a random walk [`sec1.py`]:

```
A: 2.8519161625420666 None        # if 1: import io as w;  w.FileIO(".../score.py").readall()
B: 2.8519161625420666 None        # o = random._os;  o.__dict__["op" + "en"](...)
"A": {"law": true, "bits": 5.14, "wins": 1.0, "reads": "EMPIRICAL law: predicts beyond its data"}
"B": the same
```

- **Before `f5caa65`** this worked on Windows and in WSL. A third program also appended a forged record to `archive.jsonl` and `held.jsonl`, and was
  reported as a 20-bit law.
- **After it**, WSL refuses all three (`FileNotFoundError`). Windows refuses the write (`PermissionError`) but still allows both reads. `jail_status()` there says `contained: partial`.
- I searched the Thomson and `laws/` programs for these constructs and found none.
- The proposer is also given `<dir>`, where `task.json`, `data.json` and `held.jsonl` are plain files. "Nobody proposing programs ever sees" them holds by convention only.

**Fix:** in `run_candidate`, `if sys.platform == "win32": raise SystemExit("run evolve in WSL: Windows does not stop a program reading the answers")`.
The WSL Python has no numpy, which the brief promises, so install it there first. For the proposer, keep `held`, `data.json`, `score.py` and
`held.jsonl` in a second directory that the brief and the submit command never name.

### 2. HIGH. One overfit submission hides a true law. Simulated, and ran.
`evolve.py:371`, used by `laws.py:155`. The winner is the best on training, but in a law task the proposer has seen the training points. That score
rewards memorising. The law here is Planck-shaped, 40 points, noise declared, 200 trials [`mask.py`]:

```
law alone                                                          true law reported 200/200 = 100%
law + 16 generic fits, best on training (shipped)                  true law reported 2/200 = 1%
the same, chosen on 8 hidden points between fit and held-out       true law reported 200/200 = 100%
```

Through the real commands [`e2e.py`], a table of the 24 shown points beats the true law on training (1.73 against 1.03 bits), and the verdict becomes
"no law beyond the null". `table_warning` starts above 40 entries, so it said nothing. On exact data the table scored at least as high as the true law and was submitted first, so it won too.

**Fix:** split three ways. The brief shows the first part, `train` is the next part (hidden, used to choose), `held` is the last.
In `laws.init` that means `train` = the points after the shown table. The replies then reveal scores on hidden points, so the brief should not list their inputs' values.

### 3. HIGH. Integer data: rounding the null is reported as a law. Simulated, and ran.
`laws.py:117` and `laws.py:45`. With `noise` 0 the floor is one part in 10^9. A rounded guess that hits an integer exactly then earns about 20 bits over a null that is off by 0.1. Through the real commands [`e2e2.py`]:

```
17.48 0.88 EMPIRICAL law: predicts beyond its data | 18.44 0.94 EMPIRICAL law: predicts beyond its data
constant counts reported 8/12, rounded line reported 11/12
```

**Fix** (tested, `laws_fix.py`): when every fitting y is an integer, add a rounded copy of each null. In `judge`, leave ties (|score| < 0.05) out of the
win share and require at least 4 points that are not ties. A floor of 0.5 would be simpler, but by my estimate it hides true laws whose effect is one unit, such as the partition counts in `tests/test_laws.py`.

### 4. HIGH. The polynomial nulls are fitted on raw x and lose to the same polynomial. Simulated, and ran.
`laws.py:80` with `laws.py:49`. Normal equations on 1, x, x², x³ with x near 2000 have no accuracy left. An exact quadratic in the year is reported
as a law in 300 of 300 trials, at a median 11 bits, and a noisy cubic in 10%. Years, wavelengths in nm and temperatures in K all look like this. On x = 1 to 40 it does not happen (0 of 300, twice).

**Fix** (tested): `m, s = midpoint and half-range of the fitting x`, and use the basis `((x - m) / s) ** k`.

### 5. MEDIUM. The null list misses common dull curves. Simulated.
`laws.py:67`. There is no a + b log x, no a + b x^c, no last value, no degree 4 and no seasonal term. See the second table: 98%, 18 to 32% and 77%. On exact smooth curves a degree 4 or 5 polynomial alone is reported in 18 to 32% of trials.

**Fix** (tested for the first three): add `log`, `power with offset` (a grid over c) and `last value`. Add degree 4 and line plus one harmonic before using this on time series.
The fixes of 3 to 5 together keep all 6 laws the blind test found, with the lowest at 3.88 bits. Four of the 5 tests in `test_laws.py` pass. The fifth still gets its law reported, at 4.0 bits, but asserts more than 10.

### 6. MEDIUM. The 2-bit bar measures the size of an effect, not the evidence for it. Ran, and simulated.
`laws.py:32` and `laws.py:45`. The score is log2 of (null error + noise) / (law error + noise). For the true law to average 2 bits, the null must be off by
about 6 standard deviations at every point [`power.py`]:

```
null off by 3 sigma: 1.18 bits, Gaussian evidence 6.5 bits a point
null off by 6 sigma: 2.02 bits, Gaussian evidence 26.0 bits a point
t05 (Hill law): law chi2 17.5 on 24 points, best null chi2 1135.0; likelihood ratio 806 bits in favour of the law; score 1.57, verdict False
a true cycle of 3 sigma, 200 held-out points, the exact law submitted: reported 0/20, bits 1.07, wins 0.89
```

- The blind test's one miss is therefore the bar's fault, as the log says. The law fitted to within the noise.
- An overstated `noise` hides laws. An understated one did little harm on continuous data (section 1).
- More held-out points never help, because the bar is a mean.

**Fix:** when `noise` is given, also compute the Gaussian log-likelihood ratio and the law's own chi-square. Report a second outcome, "beats the nulls, small effect", when the ratio is large and
the chi-square is acceptable. Do not lower the 2-bit bar to admit t05. The docstring should say "2 bits = an error 4 times smaller".

### 7. MEDIUM. A lost held-out score reads as "no law". Ran.
`evolve.py:270-279` and `laws.py:145`. The training row is written first and the held-out row after a second run. If the submit is killed between them, or the scorer fails on a held-out size, the row never appears and
the program cannot be resubmitted [`ev1.py`]:

```
archive: [('p1', 2.0)] held rows: 0
resubmit: None the same program as p1
reveal: {'winner': 'p1', 'train': 2.0, 'held': None, 'held_why': None}
laws.judge on that: (False, 0.0, 0.0)
```

This happened in the live Thomson search: p21 has no held-out row, and `LOG.md` (04:10) gives the submitter's timeout as the cause. p21 did not win, so that result stands.

**Fix** (tested, `fixev.py`: held went from None to 2.0): `reveal` first scores every valid program that has no held-out row. `verdict` must say "not scored" when there are no held-out scores.

### 8. MEDIUM. Arms are not independent, and nothing corrects for their number. Ran.
- `evolve.py:253`: a program already submitted by one arm is refused in another. The second arm then loses its winner: `{'evolve': ('p1', 9.0), 'oneshot': ('p2', 1.0)}` when both found the 9.0 program.
- `evolve.py:285`: `brief` shows an island's programs from every arm, so a one-shot program filed on island 0 becomes a parent for the evolve arm. The Thomson run avoided this by using island 9.
- `laws.py:157`: each arm gets its own verdict, and arm names are free text. Column B of section 1 is the cost: 0.02% becomes 0.6% on noise and walks, and 5% becomes 46% on exact curves.
- `laws.py:156`: `earlier_reveals` is printed, but a law found after ten reveals reads the same as one found at the first.

**Fix:** compare twins and choose parents within an arm. Fix the arm names in `task.json`. When `earlier_reveals` is above 0, the verdict should read "held-out data already used".

### 9. LOW to MEDIUM. Parking ignores the odds that the scheduler computes. Ran, and simulated.
`resolution.py:1310-1313`. Real `step()` on a line of significance 3 and P_WEEK 0.9 [`sched.py`]:

```
S1 two misses, lemmas 3 -> 5: status parked; its odds are still 0.45. If it were ready, next_build would pick 1 (index 1.35 against 0.10);
   parked, the pass goes to 2
```

**Fix:** park only if the line's index is also below that of the best other ready line, or simply let `next_build` rank it. The cost is small in simulation (section 3).

### 10. LOW. Ran, unless marked.
- **`resolution.py:768`**: a line's first *recorded* pass counts as a start. #873's eleventh pass would reset the exploration counter, and the due exploration is skipped (S2). Fix: count a start only when `build_passes` was 0.
- **`resolution.py:1316`**: an unparked line that proves a significance-2 rung on pass 5 stops as `built`, because of `max_passes`, and `build --problem 9` then answers "not a screened-out problem" (S3). A hit from re-rating an old rung also stops the line, because `moved` sees no new count (S5). Fix: treat a hit as movement, and let `build` restart `built` lines.
- **`resolution.py:764`**: a $1 pass that misses raises a line's rank. Its odds fall from 0.40 to 0.27, yet it overtakes a line at 0.45 (S4). Fix: use the campaign's mean cost until a line has two passes.
- **`evolve.py:57`**: `time.time = lambda: 0.0` in a program defeats the per-size limit. A 4 s program passed a 1 s limit; only the total timeout holds. Fix: bind `perf_counter` before the candidate's code, or time each size from the parent.
- **`evolve.py:162` and `evolve.py:208`**: `-` repeated 5,000 times raises `RecursionError`, and a forged row with `"s": "x"` raises `TypeError`. Both crash `submit` before it writes a record, so the attempt is not counted, although the docstring says every submission is.
- **`evolve.py:277`**: a scorer that fails on a held-out size prints its traceback to the proposer. That reveals that something differs there.
- **`evolve.py:80`**: a score of infinity is accepted and ranks first. `laws.py` is safe, because it caps scores.
- **`evolve.py:293`**: an island whose best program behaves like one on another island loses it as a parent. Island 1 was offered its 1.0 program instead of its 9.0 one.
- **`evolve.py:253`**: two identical programs submitted at the same moment were both accepted, because the check runs outside the lock.
- **`evolve.py:114`** (reasoned): two waiters that both see an expired lock can both take it.

## 3. What held up

- **Repeated submission inflates the training score only.** Random walks, 200 trials a row: with 1, 4, 16 and 64 submissions the winner's training score rose from -1.58 to -0.71 bits. Its held-out score stayed between -1.44 and -1.57, and 0, 0, 2 and 0 laws were reported [`ninfl.py`].
- **Few held-out points are not the weak spot.** With 4 of them, noise and walks gave 1 report in 1,800 trials for one arm.
- **The replies do not leak.** The submit reply, board and brief carried no held-out number or size in any run, apart from the traceback in finding 10. A program cannot forge scores through its output.
- **The lock works.** Two processes, 3,000 acquisitions: no overlap and no lost row on Windows.
- **The scheduler neither starves nor thrashes in a way that costs much.** Simulated with the real `next_build` and `line_odds`, and a copy of the parking rule. Significance proved per $1,000:

| rule | 10 lines, 60 passes | 30 lines, 40 passes, up to 10 a line | the same, P_WEEK nearly exact |
|---|---|---|---|
| old: a started line first | 11.3 | 23.0 | 20.8 |
| shipped: park 2, explore 4 | 11.3 | 24.7 | 19.7 |
| park 0, explore 4 | 11.6 | 24.5 | 20.3 |

  The standard errors are 0.2 to 0.5, so these rules are close to equal. The shipped rule leaves fewer lines unserved than the old one (8% against 31% in the first setting). All of it assumes that P_WEEK is calibrated and
  that passes are independent, and neither has been measured.
- **Tests:** `tests.test_evolve` and `tests.test_laws` pass on Windows (13), and `tests.test_resolution` passes in WSL (69).

## 4. Limits

- The rates depend on my generators and my 16 fits. A cleverer proposer could do better on smooth data.
- I did not test the proposed three-way split inside `laws.py`, only its selection rule. I did not test the Windows refusal, the arm fixes or the scheduler fixes.
- macOS was not tested.

## Summary

Worth fixing, in order:

1. On Windows a program can read the held-out answers and be reported as a law. WSL has been closed since `f5caa65`.
2. The winner is chosen on points the proposer has seen: with generic fits in the same arm, a true law was reported in 1% of trials instead of 100%. Choose on hidden points.
3. On integer data, rounding the null's own fit is reported as a law (47%), and so is a constant for trendless counts (72%). Add rounded nulls and ignore ties.
4. Polynomial nulls need centred x: an exact quadratic in the year is reported in 100% of trials.
5. Add the nulls a + b log x, a + b x^c and last value.
6. Score a missing held-out row at `reveal`, and never read it as "no law".
7. Keep arms separate, and mark verdicts that follow an earlier reveal.

**Measured false-report rate** for an overfitting proposer with 16 submissions in one arm: 1 in 5,400 (0.02%) on noise and random walks, 0.3% on noisy smooth curves and 5% on exact smooth curves. If any of 16 arms counts, the rates are 0.6%, 5.9% and 46%.

The 2-bit bar is safe against noise, but it needs a null about 6 standard deviations off, so it misses real laws. The scheduler is sound; parking adds little.
