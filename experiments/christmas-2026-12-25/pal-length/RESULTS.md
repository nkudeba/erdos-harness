# Shortest binary witness for the sharp palindromic-length bound: results

25 December 2026, 18:12 to 19:25 Toronto, with a stop from 18:15 to 18:40. Predictions were written first (`PREDICTIONS.md`).

L(n) is the least length of a binary word whose prefixes have palindromic length at most n, with n attained, and which has a factor of palindromic length 2n - 1.
The bound 2n - 1 and longer witnesses (9n - 7) are from arXiv:2612.34732, which leaves the minimum open.

## Result

**L(n) = 9n - 12 for n = 4 and all n >= 6, and L(1), L(2), L(3), L(5) = 1, 7, 14, 32.** Computer-assisted proof in `PROOF.md`, trees in `TREES.md`.

**Status.** Refereed by another AI agent with its own programs (`REFEREE.md`): no wrong step, one corollary misworded at one value and now corrected. No human review.
The source paper leaves the question open in a passing remark; interest is modest.

**This is not a new theorem.** GitHub issue 267 of the-omega-institute/trureturing-research, opened 24 December 2026, claims the same formula, and issue 2936 of
the-omega-institute/trureturing-requests asks for a Lean proof. I found them at 18:53, after the proof was written. Neither page shows a review. I read both pages through a
summarising reader and did not check their proof.

What this folder adds:
- An independent proof of the same formula. The even case uses the same two length minima as theirs.
- A short argument for the odd case (Proposition 4). Theirs relies on a computer search over states with a shift argument.
- A self-contained proof of the needed half of Ravsky's length formula. The formula itself, the words U_a (Lemma 10 there) and the uniqueness of the length-11 word are Ravsky's.

Not added here: the words W_n. They are identical to the ones described in the GitHub issue (compared for n = 4 to 199).

## The proof in four lines

1. If W = UV, then PL(V) <= PL(U) + PL(W). So the part before the extremal factor has PL at least n - 1, and both parts have a known minimum length. This gives 9n - 12
   for n = 4 and even n >= 8, and 9n - 13 for odd n >= 5 and n = 6.
2. For odd n >= 7 length 9n - 13 fails: in a shortest factorisation one palindrome must cross the cut and contain all of U, which forces V's first 6a + 6 letters, and then
   V is too cheap.
3. One explicit family W_n of length 9n - 12 works for n = 4 and all n >= 6. It starts with a palindrome of length 6n - 8.
4. n = 3, 5, 6 are finite checks.

The referee's own search also found no word of length 9n - 13 for odd n from 7 to 31.

## Checks

| What | Program | Result |
|---|---|---|
| Finite steps of the proof | `check_all.py` (30 s) | pass |
| Every displayed identity and inequality, a = 2..13, n up to 79 | `check_text.py`, separate PL routine | pass |
| Length formula for all lengths <= 26; words of length 8, 14, 20, 26 with the largest PL; L(1), L(2), L(3); none for n = 4 up to length 23 | `indep.c`, from the definition, no formula | agrees |
| Length 9n - 13 for n = 7, 9, ..., 21: all U, V of the two minimum lengths | `oddcase.py`, exhaustive given the length formula | none |
| W_n: prefixes and length for n = 4, 6..80; all factors for n = 4, 6..12 | `check_all.py` | pass |
| No word of length <= T, without the length formula | `cert.py` + `rup.c` | table below |

SAT certificates. One formula says "some word of length at most T has all prefixes of PL <= n and a factor of PL >= 2n - 1"; the docstring of `cert.py` says why it is
right. Glucose writes a DRUP proof, and my own checker `rup.c` verifies it. The checker rejects all three bad proofs I gave it.

| n | T excluded | checker | control: word found at T + 1 |
|---|---|---|---|
| 2 | 6 | verified | yes, 7 |
| 3 | 13 | verified | yes, 14 |
| 4 | 23 | verified | yes, 24 |
| 5 | 31 | verified | yes, 32 |
| 6 | 41 | verified | yes, 42 |
| 7 | 50 | verified | not run; W_7 has length 51 |
| 8 | 59 | verified | not run; W_8 has length 60 |

I made no certificates for n = 9 and 10: the theorem covers them. An earlier solver run without saved proofs agreed for n = 8, and for n = 9 at lengths 67 and 68.

To make any of them again (WSL, python-sat; file sizes and hashes may differ with another solver version):

```bash
gcc -O2 -o ~/rup rup.c
bash runcerts.sh "7 50"        # writes certs/n7_T50.cnf, .drup and .log; skips finished ones
~/rup certs/n7_T50.cnf ~/palcerts/certs/n7_T50.drup    # check a saved proof
```

Files over 1 MB are outside the repository, in `~/palcerts/certs` inside WSL.

| File | Bytes | sha256 | Kept in |
|---|---|---|---|
| n2_T6.cnf | 3494 | 05ea67d3b9d65da9ae0a4c2db23703205881c848ff97da648e678615e16bc96a | certs/ |
| n3_T13.cnf | 22389 | 96462d8f8815b56a8dfa655c5cec27861248696814b788a210c8d83e1fc55736 | certs/ |
| n4_T23.cnf | 94792 | 50d2541c18df3f55de119bd743825076831f8d0b781747438c57f68e8c712fb1 | certs/ |
| n5_T31.cnf | 211012 | 0214881b90b83a2f5c29e4166b5bea002170b5f501e2d470681adc7f1a87b1fe | certs/ |
| n6_T41.cnf | 442516 | 777b481bc9f3467c437f03c5b5b782117a6d1c0088387afe77491ad1740d3dfd | certs/ |
| n7_T50.cnf | 810623 | d0de99cf189bf8461e76394532433b5f78de5128d20d486a901943d74eb8fee1 | certs/ |
| n2_T6.drup | 497 | de8a4c6fb9ec9e0d77fb554297164bc4222415f83edb2a5d54090e0d64d3004e | certs/ |
| n3_T13.drup | 86053 | 482f9d74e5e12dd613b4a624d4eac4fc9fbd9aa56c24d8cda70e4f8bb06e1348 | certs/ |
| n4_T23.drup | 3602849 | dfb26cb2c9edf9bad8d0fb6fe261d01ce128f81b5f05933c0af8f994430413a3 | ~/palcerts/certs (WSL) |
| n5_T31.drup | 22399230 | acfce1306cc83b0dcad477802e104ecad9b6ecd5928186bba65e077528425494 | ~/palcerts/certs (WSL) |
| n6_T41.drup | 131492153 | 7514db9b64b28d0d6df4199de2969e5377dbd7d04685e2625a9d2414708a5a1d | ~/palcerts/certs (WSL) |
| n7_T50.drup | 298096500 | 84c67b4750e5a673a82e94e0eae1b4926dfbcbea25f15203920e302d40b6df5c | ~/palcerts/certs (WSL) |
| n8_T59.cnf | 1300573 | 74e05417c3d7e066447e342fe393a307216f330c2ce5b43bf2ecf7c31b4e635a | ~/palcerts/certs (WSL) |
| n8_T59.drup | 1417104057 | bc8c1c1dd6ec76b83056f059e62001fe0a885f49ef94bad03a5b34968a74d2f5 | ~/palcerts/certs (WSL) |

## Predictions against outcomes

| Statement | Predicted | Outcome |
|---|---|---|
| Family proof complete for all n | 0.85 | yes |
| L(9) = 69 | 0.95 | yes |
| L(10) = 78 | 0.85 | yes |
| Checked UNSAT proofs for n = 6, 7, 8 today | 0.80 | **yes**, all three |
| The same for n = 9; n = 10 | 0.50; 0.15 | not attempted |
| General lower bound 9n - 12 for all n >= 6 today | 0.04 | **yes** |
| Some lower bound of slope above 6 for all n | 0.10 | yes |
| L(n) = 9n - 12 for every n >= 6 | 0.60 | yes |

I was badly wrong about the lower bound. The lemma in line 1 is short and standard, and I should have tried it before rating the question hard.

## Prior-art search

- By arXiv number on GitHub and Zenodo (before 17:30): one hit, a formalisation of the paper. **This search missed the answer.**
- By topic words, restricted to github.com and to zenodo.org (18:53): the two GitHub issues above; nothing on Zenodo.
- arXiv and the open web by topic words: nothing. The source paper is still version 1.
- Not searched: zbMATH and MathOverflow.

## Limits

- No human has refereed the proof. It is computer-assisted: two finite trees and a handful of small cases.
- A Lean formalisation is in progress by another agent (`lean/`); I have not checked its state.
- The large proof files exist only in WSL on this machine.

## Files

`PROOF.md` proof; `TREES.md` (made by `trees_table.py`) the two trees; `NOTE-DRAFT.md` a letter that was **not sent**; `check_all.py` (uses `ravsky_core.py`), `check_text.py`, `indep.c`, `oddcase.py` (uses `extremal.py`), `cert.py`, `rup.c`, `runcerts.sh`, `negctl.py` checks. Exploration only:
`ravsky.py`, `reduce.c`, `shapes.py`, `where.py`, `oddend.py`. `REFEREE.md` and `lean/` belong to other agents.
