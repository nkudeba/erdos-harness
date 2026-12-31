# State of the big-problems run (read this first after a context reset)

Operator, 2026-12-30: "Solve something big and meaningful. Iterate on the harness until it gets there."
Protocol, shortlist and predictions: PROTOCOL.md. Triage: triage/A-green.md, B-erdos.md, C-lists.md, D-tcs.md.

Layout:
- screen/targets-{1,2,3}.json: briefs' content (statement, frontier quoted from sources, attempt lens), built by
  web-enabled agents. `python mkbriefs.py screen/targets-N.json S/big/screen` writes one folder per attempt, where
  S = C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad.
- Attempts: no web, work only in their folder, write ANSWER.md. Referees: hostile, no notes, own checks, write ref.json
  next to the answer (S/big/screen-ref/<id>/ref.json).

Log:
- 2026-12-30 ~20:00 UTC: four triage reports in; shortlist of 12 recorded with predictions (PROTOCOL.md). Atlas notes
  for #711 #687 #161 #18 and the shortlisted prize problems (#41 #50 #120 #7 #1191).
- ~20:25 UTC: three brief-builder agents writing screen/targets-{1,2,3}.json (e41 e50 e120 g27 / gs trans srin turan /
  lac7 aper peb g16). Next: mkbriefs, 12 attempts in parallel, a referee on each, then pick the 2-3 with traction for crux
  rounds.
- ~20:45 UTC: targets-1 in. g27 dropped: Green P27 claimed solved (Li, Zenodo 20 Dec; Hou–Yang 2612.42742). e120 retargeted:
  Jiang–Xi 2610.11449 covers liminf a_{n+1}/a_n > 0, so only liminf = 0 sequences remain. Attempts e41-1, e50-1, e120-1
  running (S/big/screen/<id>-1/ANSWER.md).
- ~21:00 UTC: targets-3 in. peb dropped (Dec 2026 claims of both pi(L□L)=64 and a general disproof: crowded). lac7: Chen–Folz–Shan 2612.40224 claim large Δ only. Attempts lac7-1, aper-1, g16-1 launched.
- ~21:10 UTC: targets-2 in. gs: OpenAI refuted Gopalan–Servedio (26 Sep 2026, Lean); retargeted to the monotone case / G(d)=o(d). trans: best known n^{1/8}. srin: brief builder computed s_2 = 9, s_n >= 2 s_{n-1}; s_3 decisive. turan: Alhamdan 19 Dec claim (2n-10)/3 for n >= 1952 (AI, unrefereed). Attempts gs-1 trans-1 srin-1 turan-1 launched.
- ~16:05 local / 21:05 UTC: the app restarted and stopped all 10 attempts mid-work. Operator: "Continue but make sure you
  moderate WSL so it doesn't blow up all my resources." ~/.wslconfig now caps WSL at 4 threads, 6 GB memory, 2 GB swap,
  gradual memory reclaim, VM off after 2 idle minutes (backup .wslconfig.bak-2026-12-30). Attempts are now told: no WSL,
  light computations, and at most 5 run at once.
- **srin-1 found s_3 <= 26 < 27**: a 26-monomial integer PTF for IP on 6 bits (results/srin/ptf26.json). Checked
  independently (results/srin/check_srin.py, own code, all 64 points, standard encoding, margin >= 1). With
  multiplicativity, s_{3t} <= 26^t and beta <= 26^{1/3} < 3: Srinivasan's question (O'Donnell list #23) answered NO,
  pending a novelty search and a referee. g16-1 claims N^{log 2/log 28} = N^{0.208} for Zhao's problem (beyond 1/5).
  The other 8 had nothing yet.
- ~21:40 UTC: srin novelty: KNOWN. Amano–Tate 2019 (Inf. Comput. 269) give PTFs shorter than 3^k for XOR of k ANDs
  (k,n >= 2 except 2,2), so s_3 < 27 since 2019; the exact 26-monomial PTF and 26^{1/3} were on Zenodo 1–2 Dec 2026
  (He; Boruszewski). A blind rediscovery, not a result. Open: exact s_3, beta in [2, 26^{1/3}]. srin-1 refocused on a
  lower bound beta > 2 (a proof idea), then exact s_3.
- ~22:00 UTC: e50-1 partial, referee SOUND (modest, explicit point classes; T1 needs |y-y_n| < 1/e). Atlas #50 recorded. Not decided; numerics leave open points with 0 < f' < inf.
- ~22:30 UTC: PRIOR-ART-2 (forward citations, OpenAlex): none settled; 7 frontiers missed items (see file). g16's 0.208 would be new (nothing above N^{1/5} known). Atlas #41 #50 #120 recorded. Resuming e120 and turan with corrected frontiers.
- ~22:50 UTC: g16 referee SOUND (own checker, k <= 9; forged variants all caught). A_k = {1 + Σc_i 7^i + 7^k((Σc_i 4^i)^2 mod P)}, P prime in (4^k, 2·4^k]: g(N) >= (N/56)^{log2/log28} ≈ N^0.2080 > N^{1/5}. Prior art: nothing above N^{1/5} known. New partial result on Green P16 (Zhao's 1/3 still open). Files in results/g16/. Resuming lac7.

## Where it stands (23:05 UTC 2026-12-30), for whoever continues
- Results so far: g16 NEW and refereed sound (N^0.208 for Zhao's question, Green P16); e50 partial, sound, modest
  (overlaps Dec 2026 erdosproblemaday claims); srin a blind rediscovery (Amano–Tate 2019).
- Running: srin (lower bound beta > 2), e41, e120 (target 1/n! or 2^{-n^2}), turan, lac7. Waiting: aper, trans, gs.
  Internal agent ids and what each was told: S/big/AGENTS.md (S = the session scratchpad).
- Next: a hostile referee on each finished answer (S/big/screen-ref/<id>/ref.json, own checks, forged-failure test);
  then crux rounds on the best 2-3. Candidates: g16 (push past 0.208: several quadratic check coordinates, denser digit
  sets; the attempt proved limits of its own method, read them first), e50 (decide whether some x has 0 < f' < inf;
  numerics did not exclude it), srin (beta > 2). Before any crux round: forward-citation prior-art check (PROTOCOL.md).
- Pacing: 11% of the 5-hour window, 35% weekly at 23:05 UTC. At most 5 agents at once; no WSL.
- ~23:15 UTC: e41-1 partial (no uniformly dense block profile; limsup/liminf >= 1 + 1e-11 e^{-11.34/c^3}); referee running (S/big/screen-ref/e41/). Running: srin, e120, turan, lac7, e41-referee.
- ~23:30 UTC: lac7-1 partial, narrow (covering graphs of Δ<=6 plus fibre matchings; Δ<=5 plus fibre max-degree-2; K□H with Δ sum <= 7; some 7-regular Cayley graphs; 'twin absorption' lemma). Not refereed yet (low priority). aper resumed.
- ~23:45 UTC: e41 referee SOUND (modest, beyond Iro007). Atlas #41. Crux for #41: B_3 sets with A(N) >= cN^{1/3} concentrated on singular fractal-like pieces at fine scales. trans resumed.
- ~00:10 UTC 12-31: trans-1 claims s >= n^{1/5} (and deg >= n^{1/3}) for transitive f, from s·deg >= √n, s·fbs(f,0^n) >= n, Kulkarni–Tal, Huang; beats the brief's n^{1/8}. Referee running (S/big/screen-ref/trans/); novelty check next when a slot frees.
- ~00:25 UTC 12-31: srin-1 final: s_3 = 26 exactly (computer-assisted lower bound, 294 candidates with Farkas certificates; NOT yet refereed), s_4 <= 77 (CHECKED independently: results/srin/check_srin77.py, 256 points, margin 2; beats 26·3 = 78, beta <= 77^{1/4} ≈ 2.962257), second-moment lower bound s_n > 4.91·2^n for n >= 14 (not refereed). Novelty check for srin-new and trans running (results/NOVELTY-2.md).
- ~00:40 UTC 12-31: trans referee SOUND for all three claims (s·deg >= √n; fbs(f,0^n) = n/m0 <= ... ; s = Ω(n^{1/5}), deg = Ω(n^{1/3})); referee thinks it routine, possibly folklore; novelty pending (results/NOVELTY-2.md). srin referee (exact 26, second moment) running.
- ~01:00 UTC 12-31: NOVELTY-2 (results/NOVELTY-2.md). srin: s_3 <= 26 old (Amano–Tate 2019); s_3 >= 26 NOT FOUND; s_4 <= 77 NOT FOUND (Amano–Tate full text unread, it implies 78); 4.91·2^n NOT FOUND.
  trans: the brief's n^{1/8} baseline was WRONG: Chaubal–Gál (ECCC TR20-134, TCS 2023) already have s >= n^{1/6}. s = Ω(n^{1/5}) and deg = Ω(n^{1/3}) NOT FOUND.
  I re-derived deg·FC(f,x) >= n myself (a maxonomial M meets a sensitive block at every x: fix the variables outside M, the top coefficient survives; transitivity averages over images of M), so deg^3 = Ω(n) with Kulkarni–Tal. Sound; routine, possibly folklore.
  The cached PDF from the search was deleted. gs resumed (last queued attempt).
- ~01:15 UTC 12-31: crux round for trans prepared (crux/targets-trans.json; briefs S/big/crux/ctrans-1..3: fixed-point route, spectral/degree, certificate packing). Launch as slots free (5 running: e120, turan, aper, gs, srin-referee).
- ~01:40 UTC 12-31: turan-1 partial (computer-assisted): Turán holds for 2 <= n <= 10 (s >= n-1), and s >= 9 for all n >= 10; beats explicit bounds for 11 <= n <= 22. NOT refereed yet (next free slot). ctrans-1 (crux, fixed-point route) launched.
- ~02:00 UTC 12-31: srin referee SOUND: s_3 = 26 exactly (own search twice, 294 Farkas certificates rechecked exactly, controls) and the second-moment bounds (s_3 >= 23 by hand; s_14 >= 80607; 4.91·2^n needs the computer value, 4.49 by hand). With the checked s_4 <= 77: new on Srinivasan's PTF-sparsity question (novelty: not found; Amano–Tate full text unread). Turán referee launched.
- ~02:20 UTC 12-31: e120-1 unsure: barrier for random-test+union-bound proofs at log-gaps >= θ ln n (model A1-A6), not refereed; Atlas #120. ctrans-2 (spectral/degree) launched.
- ~02:40 UTC 12-31: aper-1 partial: rt(A) <= rt(A/σ)+t for congruences with a singleton class or classes of size <= 2; rt(A) <= rt(A/σ)+n-c under an in-class order with least/greatest elements; B2 reduces to simple automata plus a local inequality (*') (held on 146k congruences); 'merge all at once' fails at n = 9. Not refereed (modest). ctrans-3 (certificate packing) launched.
- ~03:00 UTC 12-31: gs-1 partial: G(d) <= tanh(π/2)·d + 47 ≈ 0.917d (first bound below the trivial d, per the brief's sources), from (1−t²)|P'(t)| <= d(1−P(t)²) for the bias polynomial; barrier 0.866d for univariate methods; (A) open with a conjecture and a refutation criterion checked on all 7.8M monotone functions of <= 6 variables. Referee launched (S/big/screen-ref/gs). Novelty check TODO (with turan's).
- ~03:30 UTC 12-31: ctrans-1 partial: (A) by composition (s(f∘g) <= s(f)s(g), compositions stay transitive) the conjecture s = Ω(n^{1/3}) is EQUIVALENT to s(f)^3 >= n for every transitive f; the route fbs(f,0^n) = O(s^2) to n <= m0·s^2. (B) n <= (16(m0−1)Φ+4)·s0, so s >= (n/2052)^{1/3} when min(m0,m1) <= 3. Not refereed.
  My own check (results/ctrans/sens_dfs.py, exhaustive DFS with propagation over orbits; agrees with brute force for n <= 7): min sensitivity of non-constant cyclic f is 2,2,3,3,3 for n = 3..7; s <= 3 exists at n = 9 but not n = 8, 10, 12, 16; s <= 4 exists at n = 12. A transitive f with s^3 < n (s = 3 needs n >= 28) would refute the conjecture. ctrans-1 resumed on that search.
- ~03:50 UTC 12-31: turan referee SOUND (a: n <= 10 re-run with own code, different canonical form and solver; b: induction from n = 10 valid, n = 11..16 re-run; c: literature comparison not checkable). Novelty agent launched for turan, gs, ctrans reformulation, e120 barrier, aper (results/NOVELTY-3.md).
- ~04:10 UTC 12-31: ctrans-3 partial: packing theorem for all transitive f, s0 >= n/(c1(c1+2c0)) for any 1-certificate with c1 ones and c0 zeros (generalizes Chakraborty's minterm-transitive case); fractional form s0·s1 > n/(6·FC(f,1_T)); so s = Ω(n^{1/3}) when that certificate has O(s) zeros. Not refereed.
- gs referee SOUND (Theorem H via the biased Poincaré inequality plus Russo; tanh(π/2)d + 47 with true excess < 0.78; B(d) < d for odd d >= 3, even d >= 10; barrier first-order only, H1+H2 gives about 0.78d numerically). Files results/gs/. gs resumed to prove H2 and make 0.78d rigorous.
- Crux on g16 prepared (crux/targets-g16.json; S/big/crux/cg16-1, cg16-2); cg16-2 (beyond digit forcing) launched; cg16-1 waits for a slot.
- ~04:30 UTC 12-31: NOVELTY-3: Turán n <= 10 and s >= min(n-1, 9): NOT FOUND (best published for 11 <= n <= 22: Sun ≈ 6n/17, Turán n/4). G(d) <= 0.917d: NOT FOUND (O'Donnell: nothing better than d known; FHKL's d/(2π) is monotone only). s^3 >= n equivalence and the cyclic table: NOT FOUND as stated (ingredients published). e120 barrier: NOT FOUND (Kawane's is different). aper: singleton-class lifting PARTLY KNOWN (Grech–Kisielewicz, Rodaro–Venturi); "+t" and in-class order not found. Cached PDF deleted. Atlas #120 updated. cg16-1 launched.
- ~04:50 UTC 12-31: ctrans-2 partial: equivariant Huang theorem s(f)^2 >= wdeg(f_σ) for any automorphism σ (σ = id is Huang; sharp); corollary s >= √n for cyclic f with f(0) != f(1); barrier AND_k∘OR_k against s >= deg^c, c > 1/2. Referee for ctrans-2 + ctrans-3 launched (S/big/screen-ref/ctrans).
- ~05:10 UTC 12-31: gs follow-up: H2 and H_k proved for all Boolean f; Theorem C: G(d) <= ((√17−1)/4)d + 0.63 + 2.5/d ≈ 0.7808d (explicit dual certificate); the H1+H2 limit is exactly (√17−1)/4 and any fixed H_1..H_K has the same limit, so this family cannot give o(d). Referee resumed on Theorem C.
- ~05:30 UTC 12-31: gs Theorem C refereed SOUND (certificate checked independently for d <= 2000; 'whole H_k family' only numerical). Crux on gs prepared (crux/targets-gs.json: explicit γ lower bound; multivariate upper bound); cgs-1 launched.
- ~06:05 UTC 12-31: ctrans referee: (I) equivariant Huang SOUND as stated, tight (AND_k∘OR_k cyclic); (II) packing theorems SOUND, two non-fatal errors (fractional 3(ii) gives n^{1/(3+α)}, one barrier inequality false at k = 4, conclusion holds; the author's GAP is true for even k >= 4). Neither beats n^{1/5}. Novelty-4 launched (cg16 1/4, equivariant Huang, packing).
- ~06:20 UTC 12-31: ctrans-1 search addendum: s <= 3 only at n <= 7 and n = 9 (Z_n, n <= 55; all regular groups of order <= 28; non-regular transitive groups mostly unchecked); extremal OR3∘AND3, AND3∘OR3, AND3∘NAE3, Fano at n = 7; s <= 4 at n = 8..12, 14, 16. Every small example has n <= s^2: no sign of s^3 < n. N(3) = 9 proved except two cases. cgs-2 (multivariate G(d)) launched.
- ~06:40 UTC 12-31: cg16-2 referee SOUND: own sympy derivation D^4·disc(K) = 27v^4(2v+3)S(v), a second Gröbner elimination agrees; F_p solution counts p(p−1)(1+#roots S) for all p in 7..199; good-prime enumeration puts every solution in the pattern's orbit; forged failures caught. g(N) >= N^{1/4}exp(−3√log N) stands (wording: the F_p^4 lemma only for good p). Second independent referee launched (S/big/screen-ref/cg16b); novelty-4 running.
- ~07:00 UTC 12-31: cg16-2 second referee SOUND (end-to-end rebuild, |A| up to 253, N ≈ 10^21, forged failures caught; constant 3 has slack, 2 + o(1) suffices; good primes from Chebotarev for one S_3 field). g(N) >= N^{1/4}exp(−3√log N) refereed sound twice; novelty pending (NOVELTY-4). Crux on 1/4 -> 1/3 prepared (crux/targets-g16x.json); cg16x-1 (other varieties) launched.
- ~07:15 UTC 12-31: NOVELTY-4: Zhao N^{1/4}: KNOWN — an agent-written, unreviewed Lean proof with a nearly identical method (lefttosolve2/open-math-agents, proofs/Green16.zhao_question.R1.H2.R2.H1.lean, theorem quarter_lower_bound, PR merged 19 Dec 2026: four moments in base 6p, Behrend set, primes where 10 is not a cube). Our N^0.208 is beaten by a claimed N^{log2/log14}exp(−C√log N) ≈ N^0.263 (1337isnot1337/solved-conjectures issue #1715, 12 Dec, no review). Possibly new: the explicit exp(−3√log N) and the affine-orbit classification. So cg16-2 is a blind rediscovery, and g16's "new" label is withdrawn.
  Equivariant Huang: PARTLY KNOWN (prime-power case of the corollary in Chaubal–Gál; the inequality and the all-n corollary not found). Packing: PARTLY KNOWN (n/k^2 in Chaubal–Gál Lemma 3; our n/(k^2 − c0^2) not found). Cached PDF deleted.
- ~07:40 UTC 12-31: NOVELTY-4 addendum: #1715's N^{log2/log14} construction = binary digits of a Behrend set (no u+2v = 3w) read in base 7 plus a quadratic check coordinate t^2 mod p with p ≈ 2^m; hand-checked, no rebuttal, not machine-checked. OMA's quarter_lower_bound: CI compiles and checks axioms only. No claim above 0.263 or below N^{1/3}. Details passed to cg16-1 and cg16x-1.
- ~07:55 UTC 12-31: evidence.py github-issues searches (registries incl. OMA and solved-conjectures) on 'Gopalan Servedio', 'transitive sensitivity', 'Turan sensitivity graph property', 'Srinivasan threshold inner product': no matching claim (loose matches only). Code search (Lean file names) not available without auth. cg16x-2 (upper bound) launched.
- ~08:10 UTC 12-31: cg16-1 (degree-3 route): nontrivial solutions up to affine maps = points of a genus-1 plane quintic E, exactly p(p−1)(#E(F_p)−4) ≈ p^3 solutions; only the defining linear relation holds on all, so Behrend sets fail (counterexample mod 41); no T of size p^0.79 found, no impossibility. Its Theorem A independently re-proves the external N^0.2627 claim (not new). Info passed to cg16x-1. e120 barrier referee launched.
- ~08:30 UTC 12-31: cgs-2 claims limsup G(d)/d <= 0.71328 (Fourier granularity => |P(z)| <= 2^{d−1} on the unit disk => local exponential type of P(s/d) at most τ0 = 0.85571; a positive-weight quadrature identity with H2 solves the type-τ problem); asymptotic, d0 not explicit; numerically about 0.70 with an optimized majorant. gs referee resumed on it.
- ~08:50 UTC 12-31: cg16x-1 unsure: nothing beats 0.2627; four barriers (unrefereed): no birational curve map into a 3-dim group, the swap pairs form a 3-dim component defined over F_p (~p^3 solutions) unless twisted, the component satisfies no 3-, 4- or 5-term linear relation (Behrend fails), and any check appended to the base-14 scheme caps at log2/log(28/3) ≈ 0.310. turan resumed to finish n = 11.
- ~09:05 UTC 12-31: cgs-1 unsure: no explicit γ0 > 1/2; exact searches over symmetric and block-symmetric functions stay below log Σ/log deg = 0.44; proved (A) degree <= n−1 cells keep at most n−1 of Var(S), (T) a cyclic-tournament rule on 3 sparse letters doubles degree and keeps 3p(1−p) > 2p; reduces explicit γ0 to a sparse-cell gadget nobody has. srin resumed for s_4 <= 76 / s_5 <= 227.

## Where it stands (09:10 UTC 2026-12-31), for whoever continues
- Refereed and NOT found in the literature (checked: NOVELTY-2/3/4 plus evidence.py registry searches):
  - gs: G(d) <= ((√17−1)/4)d + 0.63 + 2.5/d ≈ 0.7808d (Theorem C; first bound below d); H1, H2, H_k proved.
  - trans: s >= Ω(n^{1/5}) and deg >= Ω(n^{1/3}) for transitive f (Chaubal–Gál had n^{1/6}); routine, maybe folklore.
  - ctrans: equivariant Huang s(f)^2 >= wdeg(f_σ) and s >= √n for cyclic f with f(0) != f(1) (prime-power case known); packing n/(k^2 − c0^2) (n/k^2 known); conjecture <=> s^3 >= n for all transitive f.
  - srin: s_3 = 26 exactly, s_4 <= 77 (β <= 77^{1/4}), s_n > 4.91·2^n (Amano–Tate full text unread).
  - turan: Turán for n <= 10, s >= min(n−1, 9) for all n.
  - e41, e50: modest partial results (Atlas). e120: barrier (referee running).
- Blind rediscoveries: srin's 26 < 27 (Amano–Tate 2019); Zhao N^{1/4} (agent Lean proof, 19 Dec); our Zhao N^0.208 is beaten by the external N^0.263 claim.
- Unrefereed: gs multivariate limsup G(d)/d <= 0.71328 (referee a6bde25fd8713cf2d running); cg16-1/cg16x-1 barriers for Zhao 1/3; aper reduction; lac7 classes.
- Running: cg16x-2 (Zhao upper bound), e120 referee, gs referee on 0.71328, turan (n = 11), srin (β below 77^{1/4}). Agent ids: S/big/AGENTS.md.
- Pacing at 09:10: 14% of the 5-hour window, 47% weekly (resets 5 Jan 13:00 UTC). At most 5 agents; no WSL.
- Next: when results land, referee, novelty (web + evidence.py), save under results/, STATE, commit. Then a short write-up of the run for the user (what is new, what was rediscovered, the protocol lessons).
- ~09:30 UTC 12-31: gs multivariate limsup G(d)/d <= 0.71328 refereed SOUND (granularity, τ0 = 0.8557063872, compactness limit, quadrature identity with c_k > 0 margin 0.025, value 0.7132816; forges caught; finite-d LP reaches 0.699 at d = 61). d0 non-effective. Second independent referee launched (screen-ref/gs-multi-b).
- ~09:50 UTC 12-31: e120 barrier referee: GAP on scope. Per-block bound sound with a regularity hypothesis (A5 unnecessary; sup K = 5.796): <= 57.1η for 1/n!, O(η) for log-gaps >= θ ln n. 'Cannot be repaired' fails (positive-measure E suffices); the barrier holds only for block-separated designs with p_k -> 0 (OpenAI-style). Atlas #120 recorded. ctrans-1 (A)/(B) referee launched.
- ~10:10 UTC 12-31: cg16x-2 (Zhao upper bound) claims g(N)^3 − g(N) < (6000/1127)N for N >= 3e7, so limsup g(N)/N^{1/3} <= 1.74613, below counting's (6N)^{1/3} ≈ 1.817 (the brief's (12N)^{1/3} was loose); x+2y−3z injective off the diagonal with mean 0, Kurt >= 2 forces H >= 0.18784 (Sturm-checked); barrier: coarse-grained arguments cannot get below 4.0212 (coefficient). Unrefereed; referee launched.
- ~10:25 UTC 12-31: gs 0.71328 second referee SOUND (own derivation of steps 1–5; constants and every c_k > 0 confirmed; identity holds at type τ0 and fails above; Boolean checks clean; dropping granularity gives type 1). limsup G(d)/d <= 0.7132816 refereed twice. NOVELTY-5 launched on it and on the Zhao upper-bound constant.
- ~10:50 UTC 12-31: NOVELTY-5: gs limsup G(d)/d <= 0.71328: NOT FOUND (no public bound below d for general f; checked MathWorld 29 Dec, OpenAI family 192, Zenodo 25437965 and 25791860, GitHub threads, evidence.py registries; each ingredient known alone, granularity included). Zhao upper 1.74613: NOT FOUND (all public work is lower bounds; the N^{1/4} bound is also in Yekhanin arXiv:2610.19960; B_h variance methods give only ≈6.48N; no kurtosis argument). Cached PDFs deleted. gs 0.713 = strongest result: refereed twice, novelty not found.
- ~11:05 UTC 12-31: cg16x-2 Zhao upper bound referee SOUND: with the per-value definition of trivial, k >= 533 gives k^3 − k < (2000/1127)(3N − 5/2), so limsup g(N)/N^{1/3} <= 1.7461268; exact Sturm maximum −1.648e−7 (tight but exact); 4.0212 barrier reproduces but is informal. Novelty NOT FOUND (NOVELTY-5). Second referee launched (screen-ref/cg16x2b).
- ~11:20 UTC 12-31: ctrans-1 (A) and (B) referee SOUND: conjecture <=> s(f)^3 >= n for every transitive f (needs closure under composition: MAJ3 has s = 2 < 3); n <= (16(m0−1)Φ+4)P0, s >= (n/2052)^{1/3} when min(m0,m1) <= 3 (composition cannot remove 2052); N(3) = 9 sound except two cases, no explicit N(3) bound. cgs-3 (make the 0.71328 bound effective) launched.
- ~11:40 UTC 12-31: cg16x-2 second referee SOUND (own rational Sturm code and an independent duality bound: max −1.6484e−7). Trivial = per value (coefficient-matching, as in the brief and Ruzsa's setting); under identity-only every 2-set fails, so that reading is vacuous. Zhao upper bound limsup g(N)/N^{1/3} <= (6000/1127)^{1/3} = 1.7461268002 refereed twice, novelty not found. Both headline results (gs 0.713, Zhao 1.7461) now refereed twice + novelty not found; publishing awaits the user's yes.
