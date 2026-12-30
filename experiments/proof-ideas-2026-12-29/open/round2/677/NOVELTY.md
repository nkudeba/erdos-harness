# Erdős #677: novelty check for C1–C4 (searched 2026-12-29)

Notation: A=(n,n+k], B=(m,m+k], m≥n+k, equal lcm.

## Verdicts

| Claim | Verdict | Earliest / strongest public source |
|---|---|---|
| C1 anchor lemma | **known** | k4its1t, *Equal LCMs of consecutive blocks*, §"A fixed rational direction" (GitHub, commit f9c2cf5, 2026-11-29). Also Kapre, hexagon:2612.05245 = aiXiv:2612.08173, Lemmas 3–4 (2026-12-21). Wu, PALOMAR-2026-11-29-000011, covers the (2,1) case. |
| C2 cofactor ≥3 and 4x≠3y | **known** (strictly weaker than a published result) | Kapre, hexagon:2612.05245, Corollary 2. Wu's Lean (k≤1024) and paper argument (all k) exclude prime powers in A. |
| C3 m≥16000(k+1), n>5660k | **partly known** | Explicit linear bounds exist only with smaller constants: Kapre n≥89k+5, m≥179k+10. Superlinear bounds hold only for large k. 16000 and 5660 were not found anywhere. |
| C4 no y=2x (k≥2, k≠3) | **known** | Wu, PALOMAR-2026-11-29-000011: doubled pair, Lean for 2≤k≤1024, paper argument for all k. Kapre Cor. 2: 2∉J for every k≥2. |

## Details

### C1: known
- **k4its1t**, repo `k4its1t/erdos-677-length-five`, file `paper/sections/transport.tex`, subsection "A fixed rational direction". The file's only commit is f9c2cf5, 2026-11-29, and it is in the consolidated PDF dated 6 Dec 2026.
  - Statement: pick a pair with ratio r/s in lowest terms. For v∈B with r∤v, each prime power of v divides a nonzero sv−rw with w∈A, and |sv−rw|≤(r+s)(k−1). Hence v | Λ_{(r+s)(k−1)}.
  - This gives m+1 < μ·exp((26/25)·r(r+s)/(r−1)), and the weaker form log((m+1)/k) ≤ 2(log 4)(r+1).
  - That is C1 exactly, including the uniform "every pair" consequence, with different constants. Theorem "Small reduced numerators" then shows that every reduced (m+j)/(n+i) has numerator ≥9.
- **Kapre**, "Separation and prime powers in disjoint blocks with equal least common multiples", Hexagon 2612.05245v1, cross-posted as aiXiv:2612.08173, deposited 2026-12-21.
  - Lemma 3 (quote): "q divides sx − ty ≠ 0 and q ≤ H".
  - Lemma 4: H ≤ (s+t)κ.
  - It is a preprint, not refereed. It is AI-assisted and computer-assisted, with a Lean reduction.
- **Dickson Wu**, PALOMAR-2026-11-29-000011, repo `DicksonWu654/conjecture-attempts/Erdos677`.
  - It proves the (2,1) instance: each prime power of an odd later y divides |2x−y| ≤ 3(k−1), so m+1 ≤ 729k.
- Special cases:
  - The (1,1) line appears in Danesh–Bianchetti (IJMTT 72(9), 2026, Prop. 2), Mauricio-Leyva (Lemma 1) and the Solitude1312 notes.
  - The (2,1) line appears in aaronFortuno PROOF.md and in Kuprel `677/notes.md`, Lemma 4.
- The constants 1.80 and 2.0777 do not appear verbatim anywhere. The method and the form of the bound are known.

### C2: known
- **Kapre, Corollary 2** (computer-assisted).
  - It proves m−n≥17k+2. Every reduced s/t∈J has s+t≥19, s≥10, t≥5. Prime-power cofactors are ≥5 in A and ≥10 in B. J∩(1,3) contains no integer.
  - Consequences: x/gcd(x,y) ≥ 5 > 3. The ratio 4/3 has s+t=7<19, so 4x≠3y. A has no p or 2p, and B has no p, 2p, 3p or 4p. Kapre's proof route is the same as C2's: B is prime-free, explicit short-interval primes (Kadiri–Lumley), prime-gap tables to 4e18, and a search with m<1.5e10, k≤382.
- **Wu**: no collision if A contains a prime power.
  - Lean covers 2≤k≤1024.
  - For all k, the README's paper argument uses Dusart Prop. 6.8.
- **k4its1t**, Theorem "Small reduced numerators": every reduced ratio y/x has numerator ≥9.
- **Mauricio-Leyva** (verified on erdosproblemaday) uses the same Schoenfeld-1976 (1/16597, x≥2,010,760) plus finite-search machinery as C2, but only for d≤9k.
- Already in the triage list: B has no prime, and P∈A with n>23k forces 2P∈B.

### C3: partly known
- Explicit bounds for all k:
  - Kapre: n≥89k+5, m≥179k+10, n+m≥340k+19, m−n≥17k+2.
  - Danesh–Bianchetti Prop. 18/22: m>5k, n≥k.
  - Mauricio-Leyva: m−n>9k.
- Bounds for large k only:
  - Danesh–Bianchetti Thm 23: d ≥ c_η k^{3/2−η}.
  - frontier-math-lean (ethanrimes): m ≥ ½k^{40/21}.
  - k4its1t uniform section: m−n ≫ k^{14/9}/(log k)^{133/18}, and no solution with m ≤ k^A for large k.
- No source gives m≥16000(k+1), n>5660k, or 6.38k ≤ n0(k) ≤ 21.8k. The linear constant is new; the type of result is not.

### C4: known
- **Wu** proves there is no collision when a later term is twice an earlier term.
  - Lean covers 2≤k≤1024.
  - The README's paper argument (Dusart) covers every k. Wu's README singles out this uniform doubled-pair bound as its main new step.
- **Kapre** Cor. 2: J∩(1,3) contains no integer for k≥2, so 2∉J. This is exactly C4's window 2n+2−k ≤ m ≤ 2n+2k−1, with no condition on n. Kapre cites Wu for the doubled-pair witnesses.
- Partial versions:
  - Kuprel Lemma 4 (n>22k gives m<2(n+k)).
  - Ethan-prog-netizen k7_doubling_obstruction (k=7 only).
  - aaronFortuno PROOF.md (asymptotic only).

Note on quotes: the safety rules allow one short quote from fetched material per response. That quote is the Kapre Lemma 3 line above. Every other entry gives an exact locator (theorem, lemma or section) and a paraphrase.

## Sources and queries checked (answer: ok = read, empty = no hits, failed = could not read)

### GitHub (REST search API, unauthenticated, with a 7 s delay between calls)
- repo search "erdos 677": ok, 40 repos.
- repo search "erdos-677": ok, 40.
- repo search "erdos677": ok, 8.
- "lcm consecutive 677": ok, 1.
- "erdos lcm consecutive": ok, 2.
- "677 lcm blocks": ok, 2.
- "lcm disjoint blocks": ok, 2.
- "least common multiple consecutive integers": ok, 1.
- "equal lcm consecutive": empty.
- "lcmInterval": empty.
- "erdos problem 677 in:readme": ok, 140, mostly unrelated.
- The first tries of the last four queries failed (rate limit); the reruns were ok.
- Repos cloned and read (README, theorem/lemma statements, tex/PDF/Lean names), 46 in all, ok. None was executed.
  - Boente-cyber mixed-lengths; DicksonWu654 conjecture-attempts.
  - Ethan-prog-netizen ×22: k5-section7-audit, k5-v162, k8-conditional, length-five (+v160, v161), length-six (+v159), partial-results-2026-12, phase-plane, release1–4 (incl. modular-frey-kraus, k6-unconditional, lower-regime), tier1 (+v2, v3), uniform-effective-finiteness, epad-submission-v148, k5-epad-release-v153.
  - IvanGrigin; KDDavis91; Kuprel/erdos; Mauricio-Leyva ×2; MaxwellLaw; T-Julsgaard; WSGMReallyAi (LICENSE only); WilfredTheChicken (README only); aaronFortuno; adriangmweb.
  - hyun-J-O; k4its1t; l4h_7A47; laaielichter; lean4human 8BCA; nik190799; omk0930; qrdlgit; tanoy2k; tiqueagatho; vibemathing.
- Solitude1312/open-math-agents research/erdos-2026-12-02/677 (LCMApproximants.md, finding.md): ok. Height searches plus the (1,1) transport; no novelty claim.
- File grep across clones for cofactor / twice / doubled / sx−ty / alignment terms: ok. New hit: k4its1t transport.tex (see C1).

### erdosproblems.com
- /forum/thread/677: ok, 8 comments, posting suspended.
- Proof-claims page: ok, "No proof claims have been submitted yet".
- Problem page /677: ok.

### erdosproblemaday.com
- /problem/677 day page: ok.
- All 37 submissions read: ok.

### erdosproblems.ai
- /problems/677: ok (Open, no claim settles it).
- Wiki page: ok.
- /api/v1/problems/677/comments: empty.
- Claims list: failed (it renders client-side; the API returns 405).

### Zenodo
- API and web: failed (403, bot-detection page; the unblock link was not used).
- Instead, DataCite api.datacite.org/dois queries for Zenodo records: ok (19, 28, 19 and 2 hits). Descriptions read:
  - 24836249 (k=6), 25231841 (folded curves k≥7), 25294912 (Zone 1, ln k≥30000).
  - 25697417 (mixed lengths), 25330194 (Lean boundary case).
  - None of these contains C1–C4.
- Not read in full: Boente 24931042, Betzer 17637010, Kawane 24816687. Their titles and descriptions concern other aspects.

### arXiv (export.arxiv.org API)
- abs:"least common multiple" AND abs:"consecutive integers": empty.
- abs:"least common multiple" AND abs:consecutive AND abs:equal: ok, 1 hit, unrelated (steganalysis).
- abs:lcm AND abs:consecutive AND abs:Erdos: empty.
- all:"Erdos problem 677": empty.
- abs:"least common multiple" AND abs:disjoint: ok, 1, unrelated (Landau–Okhotin).
- ti:"least common multiple" AND ti:consecutive: ok, 5. All concern asymptotics or the g_k function, not #677.
- abs:lcm AND abs:blocks AND abs:consecutive: ok, 1, unrelated.
- abs:"least common multiple" AND abs:Erdos: ok, 1, unrelated (covering systems).
- abs:"least common multiple" AND abs:interval: ok, 4, unrelated.
- abs:"least common multiple" AND abs:block: ok, 7, unrelated.
- abs:"lcm" AND abs:"Erdos": empty.
- abs:"common multiple" AND abs:"consecutive": ok, 8. Only 2410.09138 (Cambie, #678) is Erdős-related; none concerns #677.
- Earlier query: abs:"least common multiple" AND abs:consecutive AND abs:Erdős: 1 hit (Cambie #678).

### Other indexes
- Hexagon search:
  - "least common multiple": ok, 24.
  - "disjoint blocks": ok, 16.
  - "677": ok, 37, ID noise.
  - "lcm consecutive": empty.
  - "Erdos 677": empty.
- Delphi.science /api/v1/find:
  - "Erdős 677": ok, 1 (Wu).
  - "Erdos 677": ok, 1.
  - "least common multiple" consecutive: ok, 5 (Wu, Kapre, Ke Yu interval sieve, MO 519996, Buttigan Schaper; the last three are unrelated).
  - "lcm disjoint blocks": ok, 2.
  - "erdos-problems 677": ok, 1.
- aiXiv:
  - /search?q=least+common+multiple: ok.
  - /problems/erdos-677: ok, 6 results: Kapre 2612.08173; 2612.05091; 2612.05084; 2612.03214 (k=5, 6).
  - /search?query=677: ok, no extra hits.
- isitsolved.com /search?q=677: ok, 56 results. All are Ethan-prog-netizen journal or Lean entries, already read through their repos, plus the formal-conjectures statement.
- isitsolved.com /problems/erdos-677: failed (404).
- Palomar/Delphi record for Wu: ok.
- frontier-math-lean 677 file: ok.
- PDFs:
  - Danesh–Bianchetti, IJMTT 72(9) 1–33 (refereed): ok.
  - Kapre hexagon:2612.05245v1: ok.
  - k4its1t erdos677.tex sources: ok.

## Bottom line
- C1, C2 and C4 are already public. C1's general (s,t) anchor lemma appeared by 2026-11-29 (k4its1t) and again on 2026-12-21 (Kapre). C2 and C4 follow from Kapre Cor. 2, and C4 is also Wu's doubled-pair theorem.
- Only C3's explicit constants (m≥16000(k+1), n>5660k, 6.38k≤n0(k)≤21.8k) improve on the public record. The best published explicit bound is n≥89k+5, m≥179k+10 (Kapre).
- Kapre and Wu are preprints or archive records, not refereed. k4its1t is a GitHub manuscript. The only refereed paper found, Danesh–Bianchetti, contains none of C1–C4 beyond the (1,1) line and m>5k.
