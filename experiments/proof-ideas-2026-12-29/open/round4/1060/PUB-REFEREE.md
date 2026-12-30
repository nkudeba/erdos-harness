# Referee report: Erdős #1060, RESULT.md + check_records.py + check_barrier.py

I wrote my own checks before running the authors' scripts. Each runs in under 6 s.
- `ref_partA.py`. It uses a theory-free fibre solver built differently from the authors' DFS: it enumerates the odd part m | n and tests whether n/h(m) = 2^a(2^(a+1) − 1). It also checks the gadget, the A1/A2 numbers, a rigorous bit count, and the published comparison number.
- `ref_partB.py` (sympy). It checks every identity quoted in Part B, the irreducibility claims in the Remark, the conic determinant, the W values, random sanity checks of B2(a)/(c), and an integer analogue of Lemma 0.

Afterwards I ran `check_records.py` and `check_barrier.py`. Both print ALL CHECKS PASSED.

Summary: **I found no false mathematical statement.** Every theorem, lemma and corollary holds, and every proof is correct up to the gaps listed below. All of these gaps can be closed in a sentence or two. The fixes are about precision, credit, internal consistency, and the scripts.

---

## 1. Item by item

### Part A

**Gadget, line 29.** "196560 = 315·σ(315) = 351·σ(351), the smallest collision of h with both arguments odd". **OK.**
- σ(315) = 624 and σ(351) = 560.
- Brute force over all odd k < 1000 gives 196560 as the smallest odd–odd collision. This covers every n < 10^6, since h(k) ≥ k².
- I cannot check the OEIS A337875 identification offline.

**n_M, line 27.** **OK.** 2^{P−1}·196560 = 2^{P+3}·3³·5·7·13.

**Theorem A, "The solutions" (lines 33–39).** **OK.**
- Both h(2^{p₀−1}·315·∏_{p≠p₀} M_p) and h(2^{p₀−1}·351·∏_{p≠p₀} M_p) equal n_M.
- h(2²·3²·5·∏M_p) = 98280·2^P·∏M_p = n_M.
- The 2r + 1 numbers are distinct: p₀ − 1 ≥ 4, while the extra solution has a = 2.
- The hypothesis p ≥ 5 is needed and is stated: M_2 = 3 and M_3 = 7 would collide with the gadget's primes.

**Theorem A, "Why there are no others" (lines 41–50).** **OK, with one gap (Fix 1).**
- The statement of Bang's theorem is correct. For a = 2, b = 1 Zsigmondy's only exception with m ≥ 2 is m = 6, since m = 2 is not exceptional because 2 + 1 = 3 is not a power of 2.
- The orders are correct: 2, 4, 3 and 12 for 3, 5, 7 and 13, and p for M_p.
- The set a + 1 ∈ {1, 2, 3, 4, 6, 12} ∪ M is correct.
- The count (6 + r)·4·8 is correct: the values p − 1 ≥ 4 are even and never in {0, 1, 2, 3, 5, 11}, and the bounds b ≤ 3 and c, d, e ≤ 1 come from k | n_M.
- **Gap (line 47).** The proof states: "The exponent of each M_p in h(k) is [p ∈ S] + [a + 1 = p]". The true exponent is [p ∈ S] + [p | a + 1], plus whatever σ(3^b), σ(5^c), σ(7^d), σ(13^e) and σ(M_q) contribute. The formula holds only because of three facts the proof leaves out:
  - M_p | 2^{a+1} − 1 iff p | a + 1;
  - given the restriction on a + 1, p | a + 1 iff a + 1 = p;
  - the other σ's have prime factors in {2, 3, 5, 7, 13} only (they are products of 1, 4, 13, 40, 6, 8, 14, and σ(M_q) = 2^q).
- **Recommended, not required.** The last step ("Matching the exponents … leaves exactly the 2r + 1 solutions … check_records.py runs this case analysis") can be replaced by a short hand proof. If a + 1 = p₀ ∈ M, the residual equation is h(m) = 196560 with m odd, whose solutions are exactly {315, 351}. If a + 1 ∈ {1, 2, 3, 4, 6, 12}, then S = M and the residual equation is h(2^a·m) = 98280, whose only solution is 180. So f(n_M) = 2r + 1. Both finite facts are brute-forced in `ref_partA.py` (k < 450).
- Bang's theorem can even be dropped. Write T = M ∖ S.
  - Every p ∈ T satisfies p | a + 1.
  - 2^{a+1} − 1 ≤ 12285·∏_{p∈T} M_p < 2^{14+Σ_T p}.
  - |T| ≥ 2 would force a + 1 ≥ ∏_T p > 14 + Σ_T p, a contradiction.
  - |T| = 1 leaves only a + 1 ∈ {p₀, 2p₀, 3p₀}, and the cases 10, 14, 15 and 26 fail by factoring. This is checked in `ref_partA.py`.
  - T = ∅ needs 2^{a+1} − 1 | 12285, which gives a + 1 ∈ {1, 2, 3, 4, 6, 12}.

**Symbolic case analysis in check_records.py (`symbolic_count`).** **OK. It covers every case** once a + 1 is restricted by Bang.
- The loop runs over a ∈ {0, 1, 2, 3, 5, 11} ∪ {p − 1}, b ≤ 3 and c, d, e ∈ {0, 1}, with S forced.
- The 2-exponent counts a, Σ_S p and v₂ of the small σ's. That is correct, because σ(2^a) is odd and σ(M_p) = 2^p.
- The odd part check `small == 12285` also rules out any stray M_q factor in the small σ's.
- The M_p exponents are 1 by the forced S. A value a = p − 1 never lies in `small_sigma2`, since p ≥ 5.

**Independent recomputation.** **OK.**
- My solver confirms f(n_M) = 2|M| + 1 on all 1024 subsets of {5, 7, 13, 17, 19, 31, 61, 89, 107, 127}.
- For M = {5, 7, 13, 17, 19}, the 11 solutions are exactly the ones Theorem A describes.
- `check_records.py` reports agreement on 70 sets, which matches "all 64 subsets … and on 6 larger sets".

**Corollary A1 (lines 58–68).** **Numbers OK. Wording problem (Fix 8).**
- n = 502195626431459092275897275742487094231040 = 2^64·3³·5·7·13·31·127·8191·131071·524287 ≈ 5.022·10^41.
- f(n) = 11 is confirmed by my solver. "at most 5.03·10^41" is true.
- The f = 9 number 1826980530660612389572800675840 equals n_{5,7,13,17}, and f = 9 is confirmed.
- The comparison number 2^10·∏(first 11 even perfect numbers) ≈ 4.246·10^212 is correct, and my solver confirms f = 11 for it.

**Corollary A2 (lines 70–74).** **OK. The script's justification is flawed (Fix 4).**
- P = 716504638, so the bit count 2P + 17 = 1,433,009,293 is right.
- Rigorous argument: ∏(1 − 2^{−p}) > 1 − 2^{−4}, and 12285·15/16 > 2^{13} with 12285 < 2^{14}. So n ∈ [2^{2P+16}, 2^{2P+17}).
- The dependence on GIMPS for p > 607 is stated honestly. Lucas–Lehmer re-verified for all p ≤ 3217 in my script.

**"Checks" paragraph (lines 52–56).** **OK in substance**, but "output in `CHECKS.md`" points to a file that is not in the folder (Fix 7).

### Part B

**Setting (lines 80–98).** **OK** as a definition. The reduction "collision at a Zariski-dense set of prime points ⇒ (I)" is correct. The sentence about Yu's construction is unverified (Fix 11).

**Lemma 0 (lines 100–112).** **OK.**
- Valuations in the UFD Q[t] are the right tool. Φ_d(0) = 1 for d ≥ 2. Non-differing nodes cancel.
- [d | a_j + 1] ≠ [d | b_j + 1] forces a_j ≠ b_j, so the parent is differing.
- In an odd family, d odd ⇒ d ≥ 3.
- The top-node argument holds: Gauss's lemma, then g_j(t*) + 1 is even and divisible by the odd prime g_i(t*), so it is ≥ 2g_i(t*).
- Associates: two distinct primitive polynomials that are associate in Q[t] differ by the factor −1, and positive values at t* exclude that. The text compresses this into "their values at t* are distinct positive primes". The step is correct; saying "associates differ by ±1 since both are primitive" would be clearer (optional).
- Integer sanity check: on 2046 collision pairs with k ≤ 60000, the largest differing prime always has a parent q with label d ≥ 3. No failures.

**Theorem B1 (lines 118–139).** **OK.**
- The four proof steps are correct: label ≥ 3, label 2, label-2 edges are acyclic, and the closure argument on I.
- The even-degree argument (restrict to a line where the top form is non-zero) is correct, including r = 1.
- "At least two differing nodes" follows from Lemma 0 alone.
- The consequences paragraph needs wording fixes (Fixes 12, 13).

**Theorem B2 (a)–(c) (lines 141–151, 165–175).** **OK.**
- (a): Galois orbit, each π_k in exactly one g − ζ_k, equivariance, φ(d) | m, even degree.
- (b): disjointness.
- (c): roots of unity in Q_p are μ_{p−1} for odd p and ±1 for p = 2, which covers p | d. Hensel's lemma and compactness give the rest.
- Random tests (72 irreducible factors of Φ_d(g), d ∈ {3, …, 12}, in one and two variables): φ(d) divides every degree, there is no real root, and there is no nonsingular root mod p for p ≢ 1 (mod d), p < 120.
- Optional precision points:
  - (a) "P is squarefree over Q̄, because gcds do not change": say gcd(P, ∂P/∂t_l) = 1 for some l.
  - (d) "P = c′∏(λ − β_k) = H(λ)": take λ homogeneous, and note H ∈ Q[X] because λ can be completed to a rational coordinate system.

**Theorem B2 (d) (lines 152–154, 176–182).** **OK mathematically.**
- Disjoint affine hyperplanes are parallel, parallelism is transitive, and a Galois-fixed direction is rational.
- "Q(β₁) ⊇ Q(ζ_d)" is correct.
- The degree conditions are correct. "deg P = 2" is a special case of "deg P < 2φ(d)".
- **Problem (line 154).** The last sentence, "If g − ζ_1 is irreducible over Q̄, then P = c·Φ_d(g)", is true but has nothing to do with linear components. Because it sits inside (d), the phrase "in case (d)" in B2′ becomes ambiguous (Fix 2).

**Corollary B2′ (lines 156–162, 184–186).** **OK under the reading "every π_k is linear".**
- The proof is correct: λ(Z^r) = λ₀Z, m ↦ H(λ₀m) is integer-valued, and infinitely many distinct values of λ give infinitely many primes.
- Under the other possible reading (P = cΦ_d(g) with g nonlinear), the proof does not apply (Fix 2).
- The quadratic case is correct: m = 2, φ(d) = 2, d ∈ {3, 4, 6}, splitting field Q(√−3) or Q(i).
- Fixes 14 and 15 apply to the wording.

**Remark (limits) (lines 197–206).** **Identities OK. Main claim unproved in the text (Fix 3).**
- I verified g − ω = π₁π₂ and Φ_3(g) = P₁P₂, with P₁ = N(π₂) and P₂ = N(π₁).
- P₁ and P₂ are irreducible over Q and split into two conics over Q(ω). The text never says so, and the script does not check it.
- "Neither P_i is a polynomial in one polynomial" is true, but the text gives no argument and `check_barrier.py` does not test it. A one-line proof: the top-degree parts y²(x² − xy + y²) and x²(x² − xy + y²) are not squares, even over Q(ω). If P = F(q) with deg F ≥ 2, the top part would be c·(top q)^{deg F}.
- "(d) does not extend to every top node" claims more than the example shows (Fix 16).

**Theorem B3(a) (lines 210–212, 218–235).** **OK.**
- The conic derivation is correct.
- The Vieta descent is correct: in the equal-degree case the top part of X² + Y² is non-zero, X′ = Φ_3(Y)/X has smaller degree, and X′ is non-constant because Φ_3(c) ≠ 0.
- All constant-k cases are covered. The determinant is −(k − 1)(k + 2)/4, so the conic is degenerate exactly for k ∈ {1, −2}; it has one point at infinity exactly for k = ±2.
  - k = 1: 2·(conic) = (X − Y)² + (X + 1)² + (Y + 1)², which gives an even quicker argument.
  - k = −2: (X + Y)² + (X + Y) + 1.
  - k = 2: parabola, giving the stated pair, verified.
  - Every other k: smooth with two points at infinity, so ≅ C^×, so constant.

**Theorem B3(b) (lines 214–216, 237–249).** **OK.**
- φ(d) | 2 and d odd give d = 3. B2(d) gives a linear λ_i.
- The parent is constant on {λ_i = α}, so the λ's are proportional, and one coordinate s serves the whole cycle.
- The identity c_p((u_i − u_p)² − W_i + W_p) = −1/2 forces W_child > W_parent.
- The two-cycle case uses B3(a) together with positivity at t*.
- On the example (line 251), the parent has W = 7/16, both children have W = 3/4, and the real-part identity holds exactly.
- The non-odd two-cycle example is verified.
- I cannot check the Mills citation offline.

**What this does not do / Provenance (lines 255–276).** **OK.** Suitably hedged.

### Scripts

**check_records.py.** **Correct.** The DFS solver is theory-free, and the symbolic count is complete as explained above. Two defects:
- **Lines 216–218 (Fix 4).** The comment "P − 0.05 < sum log2(2^p − 1) < P" is **false**: the sum is P − 0.0573. The conclusion "2P + 16.5 < log2 n < 2P + 16.6" is still true (2P + 16.527). The bit count is only printed as `2 * P + 17`; nothing computes or asserts it.
- **Line 178 (Fix 5).** `assert k * sigma_int(k) == N if k < 10 ** 12 else True` checks nothing, because every one of the 11 solutions exceeds 10^12. Lines 185–190 do the real recomputation.
- Trivial: line 162 uses trial division, not Lucas–Lehmer, for p < 40, although line 163 prints "(Lucas-Lehmer)".

**check_barrier.py: does it check what the text says?**
- RESULT.md never mentions this script. Its own docstring says it "checks only the examples the text quotes", and that is mostly accurate.
- It checks the B3(a) pair and conic, the non-odd two-cycle, the factorisation of Φ_3(2t² − t + 1), and the Remark's two factorisations. It also runs a local-test example that the text never quotes.
- It does **not** check three quoted claims: "W rises from 7/16 to 3/4", the irreducibility of P₁ and P₂, and "Neither P_i is a polynomial in one polynomial".
- Its labels are stale: "(Theorem C)" should be Theorem B3(a), and "(Theorem B(c))" should be Theorem B2(c).
- It checks no theorem, which is consistent with "Part B is proved on paper only" (Fix 6).

---

## 2. Fixes

1. **Line 47 (Theorem A proof).** "The exponent of each M_p in h(k) is [p ∈ S] + [a + 1 = p]". Add before it: "M_p ≥ 31 divides none of σ(3^b), σ(5^c), σ(7^d), σ(13^e), σ(M_q) = 2^q, and M_p | 2^{a+1} − 1 iff p | a + 1, which for the allowed a + 1 means a + 1 = p." Optionally, replace the computer-delegated last step with the two-case reduction to h(m) = 196560 (m odd: {315, 351}) and h(k) = 98280 ({180}) given in §1.
2. **Lines 154/156 (B2(d) and B2′).** Move "If g − ζ_1 is irreducible over Q̄, then P = c·Φ_d(g)" into (a), or into a separate item (e). In B2′, replace "whose top node is in case (d)" with "whose top node has only linear components over Q̄ (for example deg P = 2, deg P < 2φ(d), or r = 1)".
3. **Line 205 (Remark).** Replace "Neither P_i is a polynomial in one polynomial" with "Each P_i is irreducible over Q, and neither is of the form F(q) with deg F ≥ 2: its top-degree part y²(x² − xy + y²), resp. x²(x² − xy + y²), is not a square." Add these checks to check_barrier.py.
4. **check_records.py lines 216–218.** Correct the false bound "P − 0.05" to "P − 0.06". Better, replace the comment with an assert of the rigorous argument: ∏(1 − 2^{−p}) > 15/16, `assert 12285*15 > 2**13*16 and 12285 < 2**14`, then `assert 2*P + 17 == 1433009293`.
5. **check_records.py line 178.** Remove the no-op assert, or replace it with a real check.
6. **check_barrier.py.** Relabel "(Theorem C)" → "(Theorem B3(a))" and "(Theorem B(c))" → "(Theorem B2(c))". Add the missing checks: W = 7/16 → 3/4, irreducibility of P₁ and P₂, and the not-F(q) claim. Mention the script in RESULT.md's "Provenance and checks", with the sentence that it checks only the quoted identities.
7. **Lines 52 and 274.** The text cites "output in `CHECKS.md`" and "They are listed in `CHECKS.md`", but CHECKS.md is not in the folder. Publish it alongside, or drop the references.
8. **Lines 63 vs 64–66 (internal contradiction).** "No value or bound for the least n with f(n) = 10 or 11 is printed in A212490 or anywhere else we searched." The next bullet cites a published n with f(n) = 11, which is a bound. It also cites a Lean proof of its count. Reword, for example: "A212490 lists no term for f = 10 or 11. The only published n with f(n) = 11 we found is …"
9. **Title and line 19.** "two records" and "Part A gives explicit fibres larger than the published ones" overclaim. Use "Part A gives explicit fibres larger than any published ones we found", and soften the title, e.g. "two explicit large fibres (apparently records)".
10. **Lines 67–68 (credit).** Suteu's 2020 bound for f = 9 is *exactly* n_{5,7,13,17}, so the construction n_M appears to be Suteu's, or at least contains his example. Say so where n_M is introduced (line 25). Present Part A as the exact count f(n_M) = 2|M| + 1 for the whole family plus the members |M| = 5 and |M| = 50, not as a new construction.
11. **Lines 20–21 and 97.** "Part B proves a barrier for the kind of construction Yu used" and "A construction such as Yu's … is a family of this kind" are not verified anywhere in the write-up. Either show it (name the nodes, the identity (I), and a witness point) or hedge it ("we expect constructions such as Yu's to fit this setting"). Also add that Part B needs the collisions on a Zariski-dense set; collisions confined to a proper subvariety are not covered.
12. **Line 125.** "So no such family can draw its primes from linear forms". Non-differing nodes may be linear; they just cancel. Write "can draw its differing primes from linear forms".
13. **Line 126.** "positive definite polynomials of even degree". These polynomials are not homogeneous, so write "polynomials of even degree that are strictly positive on R^r".
14. **Line 157.** "(A construction that makes the fibres grow needs this.)" This is not proved. Replace with "(A construction that evaluates one fixed family at infinitely many points with distinct primes needs this.)"
15. **Lines 158–162.** "A family with a quadratic top node would therefore produce infinitely many primes of the form an² + bn + c". Make it conditional: "… whose top node takes infinitely many prime values would …". Note that H(λ₀m) is integer-valued but may have non-integral coefficients. It is still a Bunyakovsky case after substituting m ↦ Dm + c for a common denominator D.
16. **Line 197.** "(d) does not extend to every top node." The example is not shown to be the top node of any collision family. Write "(d) does not extend to every irreducible divisor P of Φ_d(g)".

## 3. Wording problems (all)

- Title: "two records". See Fix 9.
- L19: "explicit fibres larger than the published ones". See Fix 9.
- L20–21 and L97: the claims about Yu's construction are unverified. See Fix 11.
- L52 and L274: CHECKS.md is cited but missing. See Fix 7.
- L63 vs L64–66: they contradict each other. See Fix 8.
- L67–68: the credit to Suteu is understated. See Fix 10.
- L73–74: "re-proves it by the Lucas–Lehmer test for p ≤ 607" is in fact trial division for p < 40. Trivial; optional fix.
- L125: "its primes" should be "its differing primes". See Fix 12.
- L126: "positive definite". See Fix 13.
- L127: "Yu's degrees, 2, 4 and 8, agree with this" cannot be verified here. It is harmless but should carry the same hedge as Fix 11.
- L156: "in case (d)" is ambiguous. See Fix 2.
- L157: the parenthetical claims more than is proved. See Fix 14.
- L158 and L161–162: unconditional "would therefore produce", and the integer-valued vs integer-coefficient point. See Fix 15.
- L197: "every top node". See Fix 16.
- L205: "Neither P_i is a polynomial in one polynomial" is imprecise and unproved. See Fix 3.
- L189–193 ("What is new here, as far as we found") and L274–275 ("That does not mean these are new") are properly hedged. OK.

## 4. Verdict

**PUBLISHABLE WITH THE LISTED FIXES** (16 fixes).
- All theorems (A, B1, B2, B3), Lemma 0 and Corollaries A1, A2 and B2′ are correct, and every number checks out independently: the decimal value, the f = 11 fibre, the 1,433,009,293-bit count, 101 solutions, and 4.25·10^212.
- The fixes are about precision (Fixes 1–3), the scripts (Fixes 4–7), and wording or credit (Fixes 8–16).
- None of them changes a result.
