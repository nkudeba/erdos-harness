# Collatz (3x+1): report of the 27 December 2026 attempt

Nothing here is new mathematics, and no result was reviewed by a mathematician. We hoped for a new record in one of the two
suggested places. Instead we found that both had been overtaken in 2026. We produced three checkable things:
- (A) one exact ruler for every cycle-length bound, with an independent brute-force checker;
- (B) independent, exactly certified brackets of width 1e-7 for the Krasikov–Lagarias constants lambda_k, k = 2..17, plus a
  floating-point value for k = 18. They agree with the 2003 table to within 1e-6: three printed values sit up to 9e-7 above the true
  supremum. They agree with every printed digit of the 2026 rStation table;
- (C) a reading check of the Lean statement behind the 2026 positive-density claim.

The frontier map is in MAP.md; the obstacles are in STUCK.md.

## Prior art: what was searched, and what was found

Searched on 27 Dec 2026 by topic words, several wordings:
- WebSearch:
  - "Collatz nontrivial cycle length lower bound verification 2^71";
  - "Krasikov Lagarias difference inequalities 3x+1 exponent 0.84 improved";
  - "Hercher no Collatz m-cycles m <= 91 improvement";
  - a query on the 3x+1 predecessor bound x^0.9 with KL linear programming (extended mode);
  - "217976794617";
  - Barina 2^71 cycle;
  - Mazur positive density.
- Zenodo API:
  - "+Collatz +cycle": 640 records; read the 25 newest and the 25 best matches by title, and the records 25225225, 25670625 and 25577054;
  - '+Collatz +cycle +"lower bound"';
  - '+"3x+1" +cycle +length';
  - "+Krasikov" (62 hits, 25 read);
  - final search: '+Collatz +(Krasikov OR "linear program" OR predecessor)' (85 hits, the 25 newest read, records 25252515, 25163458,
    25101833, 23025918, 25600855, 25345657 and 24143728 read as abstracts), and "+Collatz +cycle", the 12 newest.
- WebSearch, final: the KL Table 2 brackets, and Collatz cycle-length records of December 2026. Nothing beyond the above.
- arXiv:
  - KL math/0205002, read in full;
  - Hercher 2201.00406v3, read: Section 4, Theorem 27, Corollary 29;
  - Angeltveit 2602.10466, Section 1.1;
  - 2608.27617, abstract.
- GitHub: dpalmqvist/kollatz (README, and RESULTS.md read after the runs) and seshubonam/collatz-cycle-and-density-records (README).
- rStation: Collatz papers 10 v2 and 14 v3.
- ProofAtlas:
  - the front page's Collatz entries;
  - the predecessor-density release page and its exact-statement page.
- Wikipedia: "Collatz conjecture".
- erdosproblems.com: the #1135 thread, fetched today with an honest user agent; it shows 0 proof claims.

Not read:
- Barina 2025 itself (Springer answered 503 twice; left alone);
- the 600-odd other Zenodo hits;
- the PDFs and code of Gu, Levchenko and Bonam;
- the Farey-mediant and "transcendental" cycle-length preprints;
- ProofAtlas's Lean sources (a download).

What was found is summarised in MAP.md. In short:
- Every x^gamma target is moot: positive density of convergence to 1, with explicit constants, is claimed and Lean-checked by its author
  (Mazur, Sep 2026), and the KL ladder is claimed to depth 25.
- The largest claimed cycle-length bound is 29,912,458,879,543 steps (Levchenko, 26 Dec 2026), with m >= 170 (Gu, 15 Dec 2026).
- The final search (Zenodo, newest first) added four more:
  - two-sided exact KL certificates at level 20;
  - a claimed proof of Applegate–Lagarias Conjecture A for all a, negative a included, hence growth exponent 1 (Zenodo 23025918, Sep 2026);
  - explicit, astronomically weak constants for predecessor density (Zenodo 25600855, 24 Dec);
  - Zenodo 24143728.

  See MAP.md.
- None of these are peer-reviewed.

## Part A. One exact ruler for cycle-length bounds (`cycles/`)

**Statement used.** Let a nontrivial cycle of T have K odd elements and period N. If every n <= X0 reaches 1, every element exceeds X0, and
2^N = 3^K prod(1 + 1/(3n)) over the odd elements gives
alpha < N/K < alpha + delta(X0), with delta(X0) = log2(1 + 1/(3 X0)).
So K is at least the denominator of the simplest fraction in (alpha, alpha + delta). Hercher's Theorem 27 replaces delta by
(1/(3 ln 2))(3/4)/X0.

**Programs.**
- `simplest_fraction.py`: exact Stern–Brocot search for the simplest fraction. alpha and delta are enclosed in rational intervals from
  atanh series with explicit tail bounds, to about 10^-100. The inner and the outer interval must give the same fraction, or nothing is
  reported.
- `ladder.py`: the successive fractions and the X0 each needs.
- `brute.c` with `brute_consts.py`: an independent check by exhaustion. It does not use continued fractions. It scans every K in 128-bit
  fixed point (frac(K alpha) is enclosed in [K A, K A + K) * 2^-128), and prints every K that might satisfy the condition and whether it
  certainly does. The constants are computed twice, from the Fraction series and from Python's correctly rounded `decimal` ln, and must agree.

**Results.** Each line was reproduced from the literature by the ruler:

| verification X0 | least K | period N (T) | 3n+1 steps N+K | literature |
|---|---|---|---|---|
| 2^32 | 79,335 | 125,743 | 205,078 | brute force agrees |
| 2^40 | 10,781,274 | 17,087,915 | 27,869,189 | Eliahou 1993: 17,087,915 (brute force agrees) |
| 2^60 | 397,573,379 | 630,138,897 | 1,027,712,276 | |
| 2^68 and **2^71** | 72,057,431,991 | 114,208,327,604 | 186,265,759,595 | Hercher's 2^68 figure, Wikipedia's older figure (brute force agrees at 2^71) |
| Hercher Cor. 29 (X0 >= 3*2^69) | 137,528,045,312 | 217,976,794,617 | 355,504,839,929 | Barina+Hercher, Wikipedia "as of 2025" |
| 2^75 plus a Cor.-29-type computation | 890,638,885,193 | 1,411,629,234,715 | 2,302,268,119,908 | Angeltveit 2026: "2 302 268 119 908" ("2^75 plus Hercher's techniques") |

- **Thresholds.** The rung K = 72,057,431,991 dies once X0 > 3780.39 * 2^60 by the simple rule, and > 2835.29 * 2^60 by Theorem 27. Hercher
  prints "3781 * 2^60" and "2836 * 2^60".
- **What Barina's 2^71 does alone.** It equals 2048 * 2^60, which is below both thresholds. So the simple rule at 2^71 still gives only
  186,265,759,595 steps; the simple threshold is X0 = 2^71.884. The published 355,504,839,929 needs Hercher's computer-assisted Corollary 29,
  which we could not re-check (STUCK 8).
- **What 2^75 does alone.** Theorem 27 kills the rung K = 137,528,045,312 only once X0 > 33,184.8 * 2^60 = 2^75.018; the simple rule needs
  X0 > 2^75.433. So a verification to exactly 2^75 reaches Angeltveit's 2.30T only together with a computation like Hercher's Corollary 29,
  which is what "Hercher's techniques" covers.
- **The next rungs** (`cycles/ladder.out`) are K = 890.6e9, 1643.7e9, 2396.9e9, ...; consecutive rungs differ by 753,110,839,881. The
  rung after 2.30T would need X0 ~ 2^77.9.
- **The 2026 claims against the ruler.** Bonam's K = 5,409,303,924,479 is rung 6 after 2.30T. Levchenko's (K, N) = (11,571,718,688,839,
  18,340,740,190,704) is a valid cycle shape: N = ceil(K alpha) and N - K alpha = 1.9e-14 < K delta(2^71) = 2.4e-9. Both are consistent.
  That is all the ruler can say about them: their exclusion arguments are not checked.
- **Brute force at 2^71** (`cycles/brute71.out`, 385 s on one niced core): it scanned every K <= 8e10 and found exactly one candidate,
  K = 72,057,431,991, flagged certain. So the exhaustive scan and the continued-fraction ruler agree that 72,057,431,991 is the least K
  the simple rule allows at X0 = 2^71.

## Part B. Krasikov–Lagarias constants lambda_k, independently certified (`kl/`)

**Definition used** (KL 2003, eqs. (2.8)-(2.14), written into the checker from the paper):
- LP^NT_k(lambda) asks for c_m >= 1 for the residues m = 2 mod 3 modulo 3^k such that:
  - c_m <= lambda^-2 c_{4m} + w_m min(c_r, c_{r+3^(k-1)}, c_{r+2*3^(k-1)});
  - w_m = lambda^(alpha-2) with r = (4m-2)/3 when m = 2 mod 9;
  - w_m = 0 when m = 5 mod 9;
  - w_m = lambda^(alpha-1) with r = (2m-1)/3 when m = 8 mod 9.
- KL's Theorem 2.2: a feasible point gives pi_a(x) >> x^(log2 lambda) for every a not divisible by 3.

**Solver** (`klsolve.c`):
- Feasibility is "c <= F(c) for some c > 0" with F monotone, 1-homogeneous and concave. So the solver uses averaged power iteration plus
  bisection on lambda, in doubles. Depth 16 takes 2 minutes, depth 17 takes 10 and depth 18 about 36 (4.5 GB).
- Floating point only finds candidates.

**Checker** (`klcheck.py`, standard library only, exact integers):
- It rebuilds every residue map from m, writes its own rigorous enclosures of lambda^(alpha-2) and lambda^(alpha-1) (atanh and Taylor
  series with tail bounds, outward rounding to 10^-60), and checks every inequality. It refuses `python -O`.
- It also checks **infeasibility** certificates: c with c > F_up(c) strictly in every coordinate. That proves that LP^NT_k has no
  feasible point at that lambda (proof in the docstring). It says nothing about other lambda: feasibility is not obviously monotone in
  lambda, because lambda^(alpha-1) grows with lambda.
- `test_klcheck.py`: 12 of 12 damaged or forged certificates refused, at depths 4, 6 and 8. The cases are an entry raised by one part in a
  million, lambda raised, a zero entry, a missing entry, a constant vector, a feasible vector passed off as an infeasibility certificate,
  the wrong k, and `python -O`.

**Results.** lambda_lo has an exact feasibility certificate and lambda_hi an exact infeasibility certificate; both pass `klcheck.py`.
gamma >= log2(lambda_lo). C^max is the spread of the certificate vector.

| k | lambda_lo (certified feasible) | lambda_hi (certified infeasible) | bisection lambda_k | gamma_k >= | C^max | KL 2003 Table 2 lambda_k / C^max | rStation 2026 Table 1 |
|---|---|---|---|---|---|---|---|
| 2 | 1.3534000 | 1.3534001 | 1.353400093 | 0.4365882 | 1.83169 | 1.3534010 / 1.8316920 | |
| 3 | 1.5275951 | 1.5275952 | 1.527595102 | 0.6112621 | 3.48819 | 1.5275960 / 3.4881908 | |
| 4 | 1.6122873 | 1.6122874 | 1.612287393 | 0.6891088 | 5.4952 | 1.6122870 / 5.4951954 | |
| 5 | 1.6627598 | 1.6627599 | 1.662759898 | 0.7335797 | 9.07562 | 1.6627590 / 9.0756176 | |
| 6 | 1.6944520 | 1.6944521 | 1.694452049 | 0.7608187 | 12.8769 | 1.6944520 / 12.8769418 | |
| 7 | 1.7201909 | 1.7201910 | 1.720190942 | 0.7825686 | 20.1964 | 1.7201900 / 20.1963763 | |
| 8 | 1.7449634 | 1.7449635 | 1.744963492 | 0.8031967 | 29.1315 | 1.7449630 / 29.1315157 | |
| 9 | 1.7615324 | 1.7615325 | 1.761532469 | 0.8168310 | 43.3393 | 1.7615320 / 43.3394210 | |
| 10 | 1.7771263 | 1.7771264 | 1.777126342 | 0.8295462 | 64.9799 | 1.7771270 / 64.9801068 | |
| 11 | 1.7922310 | 1.7922311 | 1.792231012 | 0.8417565 | 98.401 | 1.7922310 / 98.4009647 | 1.7922310 |
| 12 | 1.8064236 | 1.8064237 | 1.806423629 | 0.8531362 | 146.968 | | 1.8064236 |
| 13 | 1.8188237 | 1.8188238 | 1.818823796 | 0.8630057 | 223.528 | | 1.8188238 |
| 14 | 1.8307723 | 1.8307724 | 1.830772357 | 0.8724523 | 339.257 | | 1.8307724 |
| 15 | 1.8419684 | 1.8419685 | 1.841968449 | 0.8812483 | 516.322 | | 1.8419684 |
| 16 | 1.8522348 | 1.8522349 | 1.852234802 | 0.8892669 | 793.06 | | 1.8522348 |
| 17 | 1.8616887 | 1.8616888 | 1.861688756 | 0.8966118 | 1207.44 | | 1.8616888 |
| 18 | (floating point only) | | 1.870324968 | (0.9032890) | | | 1.8703250 |

**Reading.**
- **KL's own theorem** (x^0.84 from k = 11 at lambda = 1.7922310): re-certified exactly, at exactly their lambda (relative slack 2.7e-10).
- **KL Table 2.** Its gamma column (6 decimals, truncated) agrees with ours everywhere. Its lambda column agrees to about 1e-6.
  - Three printed lambda_k lie slightly above the true supremum: 1.3534010 (k = 2), 1.5275960 (k = 3) and 1.7771270 (k = 10). At each of
    these exact values the LP is **infeasible**, with exact certificates `kl/certs/klt2_k{2,3,10}.inf.gz`.
  - This is a rounding slip in the seventh digit of the 2003 table. It changes no theorem.
  - We have not seen it reported, but we did not search for errata specifically.
- **rStation Table 1** (k = 11..18) agrees with our values in every printed digit, read as rounded to nearest.
  - Rounded to nearest, the printed values for k = 13, 14 and 17 lie above the supremum. At 1.8188238, 1.8307724 and 1.8616888 the LP is
    certifiably infeasible.
  - rStation says its own certificates sit at a truncated lambda* below lambda_k, so this is about how the table reads, not an error.
- **(2 - lambda_k) k** = 2.285, 2.323, 2.355, 2.369, 2.370, 2.364, 2.351, 2.334 for k = 11..18. This is rStation's "turns over after k ~ 14",
  reproduced.
  - The local exponent -d log(2 - lambda_k)/d log k rises steadily: 0.57 (k = 8-9), 0.81 (11-12), 0.99 (14-15), 1.09 (16-17), 1.13 (17-18)
    (`kl/limit_fit.py 1.870324968`). A ceiling L < 2 would drive it toward 0.
  - This is numerical and exploratory. It agrees with lambda_k -> 2 but cannot show it; nobody should cite it as evidence of the limit.
- **Prior art for the brackets themselves.** I read dpalmqvist/kollatz `RESULTS.md` after the runs. It already gives two-sided
  certified brackets for k = 2..22, of width 2e-5 to 3e-4: feasibility plus infeasibility certificates with the same "F(C) < C" argument.
  - It says its lambda_k "agrees with Table 2 of [KL] to < 1e-6 for k = 2…9". That is consistent with our seventh-digit observation,
    which is at most 9e-7.
  - It notes that KL's eqs. (2.13)-(2.14) print 3^k where 3^(k-1) is meant. Our checker uses 3^(k-1), as the table requires.
  - The final search also found "Two-sided Exact Certificates for the Krasikov–Lagarias Systems" (Zenodo 25252515, 15 Dec 2026).
    It encloses beta*_20 in [0.9151, 0.9152] at level 20, with continuous interval exclusion (no monotonicity assumed) and a checker
    whose soundness is proved in Lean.
  - So the only things we add are narrower brackets (1e-7 rather than about 5e-5) for k <= 17, and one more independent code. Our
    infeasibility certificates are pointwise in lambda; theirs cover intervals.
- **What this adds.** An independent re-derivation of two tables, one of them unreviewed, by a program written from the 2003 paper. It
  is not a new exponent: claims reach depth 25, and positive density is claimed by another route.

## Part C. Reading check of the Lean statement behind the positive-density claim (T8, partial)

- **The statement.** ProofAtlas's exact-statement page for "Positive lower density of Collatz predecessors" shows:
  - `theorem predecessors_positive_lower_density {a : ℕ} (ha : 0 < a) (hthree : ¬ 3 ∣ a) : HasPositiveLowerDensity (predecessors a)`;
  - `HasPositiveLowerDensity s := ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℕ, ∀ X, X0 ≤ X → c * X ≤ countBelow s X`;
  - `countBelow s X = Nat.count (· ∈ s) X`, which counts n < X;
  - `predecessors a = {n | 0 < n ∧ ∃ m, collatzStep^[m] n = a}`;
  - `collatzStep n = if Even n then n / 2 else 3 * n + 1`.
- **Our reading.** This says what the prose says: positive lower natural density, constants depending on a, zero or more ordinary steps,
  distinct starts.
- **What this is not.** It is a reading of a web page, not a kernel replay. Whether the compiled theorem is this statement, and whether
  its proof is sound, needs the source (a download needing approval) and the harness's audit; see STUCK 6.
- **Lean namespace.** The development's namespace is `Erdos1135`, the catalogue number of Collatz in our own Atlas.

## What would move this next (in order)
1. T8 in full: download Mazur's supplement and pinned library (the user's approval), replay with `leanchecker`, and run the
   harness's statement-identity audit and Comparator against our own challenge statement. That would be the most useful check anyone
   could add here.
2. Add rstation.ai and proofatlas.ai to `evidence.py`, plus a per-target literature scan and a front-velocity flag (STUCK 1).
3. If a record is still wanted: re-implement Hercher's Corollary 29 (Lemma 26's case analysis) to re-check the published 2^71 bound
   (STUCK 8). It is a week. Or read Gu's 170-minima argument as a hostile referee.

## How to re-run
```
# Part A (seconds; brute force at 2^71 about 6 minutes on one shared, niced core)
python cycles/simplest_fraction.py 32 40 60 68 71 75
python cycles/ladder.py
gcc -O3 -o brute cycles/brute.c && ./brute $(python cycles/brute_consts.py 71) 80000000000
# Part B (in WSL, ~/rec-collatz; one core)
gcc -O3 -march=native -o klsolve2 kl/klsolve.c -lm
./certify_all.sh "2 3 ... 16"          # writes cert_k*.feas.gz / cert_k*.inf.gz and runs klcheck.py on each
python3 kl/klcheck.py kl/certs/cert_k11.feas.gz
python3 kl/test_klcheck.py kl/certs/cert_k4.feas.gz kl/certs/cert_k4.inf.gz
```
The certificates for k <= 13 are in `kl/certs/` (k = 17 was certified by the same steps without the bisection: `kl/certs/certify_17.log`). The larger ones are in WSL `~/rec-collatz/`, listed with sha256 in
`kl/certs/SHA256SUMS`. The solver regenerates equivalent certificates; the hashes match only for the same binary on the same machine.

## Status of runs
As of 04:50 EST, 27 Dec 2026:
- **Finished and checked:**
  - exact KL certificates for k = 2..17, both sides (`kl/certs/certify_9_16.log`, `kl/certs/certify_17.log`, `kl/certs/CHECKS.log`);
  - KL Table 2 values at k = 2, 3 and 10 certified infeasible;
  - bisection for k = 17 (589 s, 1.5 GB) and k = 18 (2134 s, 4.5 GB; `kl/certs/run1718.log`). Both agree with rStation's Table 1 and
    with dpalmqvist/kollatz to the printed digits;
  - brute force at 2^32, 2^40 and 2^71.
- **Not done:**
  - an exact certificate for k = 18. The Python checker would need about 13 GB, and the machine is shared;
  - Hercher's Corollary 29;
  - the Lean replay (T8).
- No result here was reviewed by a mathematician.
