# Referee report on PROOF.md ("The shortest binary witness for the sharp palindromic-length bound")

25 December 2026, 18:54 to about 19:10 Toronto. One referee (an AI agent), who read the paper before the text and used none of the scripts in this folder.

**Verdict.** Theorem 1 holds up. No step is wrong. One statement (the Corollary) is false as worded at one value, and nothing depends on that value.
The credit to Ravsky must be extended: the extremal words U_a are Ravsky's. **Interest: 1 of 3** (minor).

## What has to change, worst first

1. **Corollary after Theorem 2 is false as worded.** "m(2a+1) >= 6a" gives m(5) >= 12 at a = 2, but PL(00101100101) = 5 at length 11. The added "and m(5) >= 11"
   reads as a further bound, not as an exception. Write: m(2a+1) >= 6a for a != 2, and m(5) = 11. In the same way the first bullet of section 3 ("n even,
   n >= 4: at least 9n - 12") is false at n = 6 and is only repaired two bullets later. The proof treats n = 3 and n = 6 correctly, so nothing breaks.
2. **Missing credit.** Lemma 10 of Ravsky's paper (arXiv:1004.1278) is PL(aabab (bbaaba)^n bbaaababb) = 2n + 6. With a = 0, b = 1 that word is U_(n+2) of Lemma 3
   (compared by program). Ravsky also states that the length-11 word is unique up to exchange and reversal, which is the set E, and Lemma 8 there says that (bbaaba)^n has no
   palindromes of length >= 5, a relative of the window argument in Lemma 5. I found no uniqueness statement there for lengths 6a + 2, so that part of Lemma 3 may be new.
3. **The proof is computer-assisted and should say so in its status line.** Theorem 2 and Lemma 3 rest on trees that are only described. A reader needs the leaf lists or the program.
4. Small points. Lemma 3 cites a check named "Lemma 5". In Theorem 2 and Lemma 3, say outright that only upper bounds on PL are transferred, by factorisations
   with a cut in the block; that is why the trees for larger i need not be the same trees.

## 1. The paper, read before our text (arXiv:2612.34732v1, HTML, through a page tool that summarises)

- PL(w) = least number of nonempty palindromes with product w, PL(empty) = 0. P(W) = max of PL over prefixes. F(W) = max over contiguous factors. Certain.
- Main theorem: F(W) <= 2P(W) - 1 when P(W) is finite and W is nonempty (a question of Saarela, WORDS 2017). It is sharp on two letters for every n >= 1. Certain.
- Its words: lengths 1, 7, 17, 29 for n = 1..4, and 9n - 7 for n >= 5, from the period 010110. Certain: I rebuilt the words for n = 3..14 and computed P and F.
- The open remark, one sentence at the end of the Discussion: "determining the minimum length of such a binary witness is a separate extremal problem."
  Certain of the sentence. "Such a witness" is a binary word with P = n exactly and F = 2n - 1; fairly certain, from the context.
- P <= n or P = n makes no difference: F = 2n - 1 and P <= n give P = n by the main theorem.
- Nothing there makes the question trivial or already answered: no table of minimum lengths, no exhaustive search, no citation of Ravsky (as the page tool reports it).
- It is a passing remark, not a posed open problem.

**Comparison.** PROOF.md answers exactly this question, with the same definitions and alphabet.

## 2. Verdict for each step

| Step | Verdict | How checked |
|---|---|---|
| Lemma 1 | correct | by hand, all three cases, also s empty and i = 0 |
| Lemma 2 | correct | 12 rotations, maximum PL(ccc) = 6; cut at an end of the block is fine |
| Claims on f, "good" pairs | correct | by hand, and by program for x < 400, k < 60 |
| Theorem 2 | correct | own trees 66 + 66, then 35 + 35 per period (47 + 47 at i = 0); all words of length <= 28 enumerated |
| Corollary | **wrong as worded at a = 2**, harmless | counterexample above; the intended statement is correct |
| Inequality (1) | correct | by hand |
| Lemma 3 | correct | own trees 40 + 40, then 35 + 35; the enumeration gives exactly the listed words at lengths 14, 20, 26 |
| Proposition 4 | correct | each step re-derived; own search finds no word of length 9n - 13 for odd n = 7..31 |
| Lemma 5 | correct | potential checked for m < 60, window claim for m = 5..40, longest palindrome 5 |
| Proposition 6, both parities | correct | each prefix range re-derived; P = n, F = 2n - 1, length 9n - 12 computed for n = 4 and 6..60 |
| n <= 6 | correct | see section 3; 50 words of length 30 with PL 11, as claimed |

**The transfer to all i (the point most likely to fail).** The argument needs: every leaf stays good, every node stays within f, and every leaf followed by a word of E stays
within f, when PL is computed only over factorisations with a cut in the block. I computed that restricted PL for all nodes, leaves and leaf + E words, i = 1..12.
It satisfies every condition and equals PL each time. At i = 0 it does not, so the direct check there is needed, and the text does it. Three consecutive values
of i >= 1 then give all i, because adding three periods adds 18 letters and at most 6 palindromes. No prefix of the trunk is ever a leaf, so no branch is lost.

**Where f is used in place of K.** Length 11 enters only through E: after a leaf in Theorem 2, at l = 3 mod 6 in Lemma 3, and in the last step of Proposition 4, where
K = 5 <= 2a + 2. In steps 2 to 4 of Proposition 4 the lengths are at least 28, or the value 5 does no harm. All covered.

**Extra word, n = 9.** For each of the four y, the prefix y ~U of V already rules out PL(V) = 17 after at most 13 letters.

## 3. Attempts to break the theorem

SAT (own encoding, CaDiCaL): is there a binary word of length at most N whose prefixes have PL <= n and which has a factor of PL >= 2n - 1? No length fact was used.

| n | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|
| N with no word (UNSAT) | 6 | 13 | 23 | 31 | 41 | 50 | 59 | 68 |
| N with a word (SAT) | 7 | 14 | 24 | 32 | 42 | 51 | 60 | 69 |

These are the values of Theorem 1, for all n = 2..9, independently of Theorem 2 and Lemma 3. With the length table up to 28 added (from my own enumeration), n = 10, N = 77 and n = 11, N = 86 are UNSAT too.
The UNSAT answers are the solver's word: I did not check proof certificates. A plain exhaustive search gives 7, 14, 24 for n = 2, 3, 4.

## 4. Prior art

- Ravsky's formula is quoted correctly, exception included. Source: "On the palindromic decomposition of binary words", J. Autom. Lang. Comb. 8:1 (2003) 75-83,
  arXiv:1004.1278 (abstract page and an HTML copy). A survey, arXiv:2412.21145, states the same formula. The reference can be cited without "from memory".
- arXiv listing for "palindromic length", newest first, 23 papers, read today: none after 21 December, 2612.34732 still at version 1, and no title about the minimum length.
- Three web searches with generic words found no known value of the minimum length. That is weak evidence of novelty, not proof.

## 5. Interest: 1 of 3

For: a complete and exact answer for every n, with a clean formula, real exceptions at n = 1, 2, 3, 5, and an improvement of the paper's words by 5 letters.
Against: the question is a passing remark in a paper four days old. The lower bound up to one letter is two lines from a Saarela-type inequality and Ravsky's 2003 formula. What is new is
the odd case (one letter), the words W_n, and perhaps the uniqueness in Lemma 3. It would fit as a remark or an appendix to the source paper; alone it is a very short note.

## 6. Not done

I did not run or read check_all.py or the other scripts and certificates here. I read the web pages through a summarising tool, not the PDFs. No human has checked any of this.
Programs: C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\ref-pal (exh.c, trees.py, wn.py, small.c, extra.py, sat.py, paperwords.py).
