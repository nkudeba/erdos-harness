# Result: the structured protocol did not help, and the direct attempt was far stronger than predicted

Run 2026-12-29, under `PROTOCOL.md` (commit 6f87c5e, written before any answer existed). 30 proposers, 15 blind judges,
then 14 hostile referees. Answers: `answers/`. Blind grades, unblinded: `grades/` and `grades.jsonl`.

## Primary measure

Per item, B's grade against A's: **B better on 0 items, A better on 2, tied on 13.** The pre-registered bar for B was a
one-sided sign test p ≤ 0.10 in B's favour. B lost both untied items, so there is no evidence the protocol helps. In the other
direction, 2–0 is p = 0.25: not significant evidence that it hurts.

## Secondary measures

| | A, direct | B, structured | predicted A | predicted B |
|---|---|---|---|---|
| hit | **14** | 12 | 3 | 4 |
| partial | 1 | 3 | 3 | 4 |
| miss | 0 | 0 | 9 | 7 |
| correct verdict | 14 / 15 | 11 / 15 | about 11 | about 11 |
| complete (judge's view) | 14 | 11 | — | — |

The prediction of the level was wrong by a factor of four. I expected a fresh agent to find the published key idea on 3 of 15
items. It found it on 14, and the judge called 14 of those arguments complete.

## Where B lost

- #152 and #884: A committed to a verdict and proved it; B ended `unsure` with a partial idea.
- #1148: B found the key idea but ended `unsure` (wrong verdict, not complete).
- #387: both arms ended `unsure` with a partial idea. It is the only item A did not hit.

B's agents ran longer (for example #152: 85 min against 27; #884: 73 min against 53) and used more tokens. The four steps
spend the budget on data, barriers and a 54-tool scan, and the agent then commits less often. Steps 1–3 were meant to
prevent a premature commitment; on these items commitment was what paid.

## How far to trust the 14

- One judge per item, who read the idea note. "Complete" was that judge's opinion.
- **Independent check:** a hostile referee read only the brief and arm A's answer, with no note, tested the key lemma in
  Python, and wrote a verdict. See "Referee check" below.
- Recall: the probe found no recall of these problems' resolution status, and only one answer cites a source near the
  answer (#997 cites 2013–2016 partial results). The model may still know the techniques.
- Selection: these are problems that were resolved in 2026, many of them with AI help. They were chosen by the world for
  being reachable that year. The problems still open are the ones that were not.

## Referee check

A second, independent check of arm A's 14 hits: one hostile referee per answer, a fresh agent that read only the brief and
the answer (no idea note), was told to find a fatal error, and tested the key lemma in Python. **All 14 returned `sound`**,
with no first failing step (`referee/<n>-A.json`).

So two model checks, made without seeing each other, agree that a fresh agent with no harness proved 14 of the 15 train
items. Neither check is Lean or a human. The referee's measured record (CLAUDE.md, "How good are the judges?") is 48 of 48
on proofs with planted errors; how often it passes a subtly wrong proof that nobody planted is not measured. Read 14 as
"probably 12 to 14 genuine proofs", not as 14 verified ones.

## What this means for the primary goal

1. **Do not build the tool-card protocol into the engine.** It did not help on the pre-registered measure, it did slightly
   worse on every secondary one, and it took longer.
2. **The direct attempt is the strong arm, and the harness does not use it.** A fresh agent given only the statement and
   "decide it and prove it" found the published idea on 14 of 15 items, and both checks call the proofs sound. On two of these
   items the harness's own pipeline needed far more: #678 took three runs and replayed attacks before its proof assembled, and
   #435's hard step took $66 over three operator-funded resumes (CLAUDE.md). The engine never makes this attempt. It splits a
   problem into a frontier map, targets and angles, and its sessions are assigned pieces.
3. **So, on problems of this class, finding the idea is not the bottleneck.** What stops the harness on open conjectures is one
   of these, and the next test has to say which:
   - its pipeline loses capability that a plain attempt has (fragmenting the problem, partial targets, a Lean-first descent);
   - the open problems are harder in kind than the ones the world resolved in 2026;
   - too few whole-problem attempts are made on the right open problems.
4. **Next (plan step 7): the direct-attempt loop on open problems.** For each target: several independent direct attempts on the
   whole problem (no web, a Python sandbox, the arm-A brief, which allows a partial result clearly labelled); a hostile
   referee with no note on every answer; one repair round for a `gap` with the referee's report; a literature search by topic
   words on anything `sound`; and the Lean pipeline for a complete answer. A result counts only if it is sound, survives the
   search, and goes into the Atlas. Targets come first from problems with recent activity and no claim on the site.

## Step 7, first pilot on "open" problems (2026-12-29/30)

Ten recently active open problems were triaged from the site; #1131 (the sharp-order lower bound) and #911 got three direct
attempts each (arm-A brief, no web), then hostile no-note referees.

- **#1131:** attempt 1 proved min I ≥ 2 − C/n for all n, and two independent referees found it sound. Attempts 2 and 3 proved
  conditional forms (referees sound). The prior-art search then found the bound already proved, by essentially the same duality
  route, in Yi–Gill–Bu arXiv:2612.04889 (first public 2026-11-16), and also by Price and Jin (Oct 2026) and in Lean by Plasma AI.
  The sharp constant Γ(1/4)⁴/(16π²) is claimed and Lean-checked too. So: a sound blind rediscovery of a result published after
  the model's knowledge cutoff, not a new result. That makes it one more time-split-like data point for the direct attempt.
- **#911:** attempts 1 and 3 gave partial YES answers of a standard counting kind (referee: sound, likely folklore); attempt 2
  hit the output-token limit and wrote nothing. The question is settled by a kernel-checked Lean proof on the Palomar registry
  (PALOMAR-2026-12-09-000058), formalizing a November 2026 preprint.
- **The selection failed, not the attempts.** Five of the ten triaged problems link kernel-checked Lean proofs on Palomar, which
  the site words as "This project claims ...". The triage read only the text, and the topic-word search ran after the attempts.
  Fixed: `fetch_forum.py` reads the Palomar records, the ranker scores a registered Lean resolution as settled (6396cb2), and
  CLAUDE.md now says to follow the links and to search before attempting. Every outcome is in the Atlas.
- Next: re-pick targets from the full re-fetch (all 639 unsolved, links and Palomar records), keep only problems with no linked
  claim of any kind, run the prior-art search FIRST, then the same direct-attempt loop.

## Step 7, round 2: prior-art-first targets (2026-12-30)

**Setup.** A triage searched 30 open problems with no claim on the site BEFORE any attempt (GitHub, Zenodo, arXiv,
Palomar, erdosproblemaday.com, erdosproblems.ai; `open/round2/TRIAGE.md`). Every one carried December 2026 work. It
picked four open cores: #1060, #1056, #951, #677. Each brief listed the known claims and asked for progress beyond them.
3 direct attempts per problem (no web), one hostile referee per problem (own scripts), then a web novelty check.

| problem | referee | best refereed result | novelty |
|---|---|---|---|
| #1056 | 3 sound | midpoint family (2d-1)!! - 2^d and dichotomy: pentads at 1 or 4-classes at -1 infinitely often | known: Puniru01/erdos-1056-notes (2026-12-12); a rank-one barrier only partly known |
| #677 | 3 sound | no prime or 2p in the lower block for all n, k; n > 5660k | known: Kapre (hexagonmath 2612.05245), Wu (Palomar, Lean); only the constant 5660 vs 89 is new |
| #951 | 3 sound | density-one rigidity; omitted primes of convergent reciprocal sum force integrality | known: Ruzsa, Math. Pannonica 2024 (refereed); Davis notes (Nov 2026) |
| #1060 | sound, sound, gap | general polynomial-family barrier; f(n) = 11 at 5.02e41 | barrier partly new (cubres had the cubefree affine case); a(11) <= 5.03e41 new (public ~4.25e212); f = 9 known (OEIS 2020) |

**What it says.**
- Soundness is not the bottleneck: 11 of 12 answers sound under hostile referees who wrote their own checks.
- Being at the frontier is. Three of four problems' main results were already public, in sources the triage had LISTED
  without reading (#1056: Puniru01, summarised as "prime divisors of n!+f(n)"), MISSED (#677: a domain-restricted search
  of hexagonmath returned nothing, and Kapre's paper is there) or that predate the model's cutoff (#951: Ruzsa 2023/2024).
  The briefs gave the attempts a summary of prior work, never the prior work.
- The independent attempts converge: all three #1056 attempts found the same family, two #951 attempts the same rigidity,
  two #1060 attempts the same lemma. The first natural idea is the one the crowd also took.
- What survived as new is mostly limitative: barriers that say what any proof must contain (#1060's nonlinear-prime
  barrier, #1056's rank-one barrier), plus one record and one constant.

**Next (round 3): the frontier ratchet.** Give the next attempts the novelty reports (the exact public frontier, with
sources), the round's refereed results, and a distinct lens each: avoid the crowd's first idea; import a tool from another
field; build the ingredient the barrier says is missing. Then referee and novelty-check again.

## Step 7, round 3: the frontier ratchet (2026-12-30)

**Setup.** Briefs for #1060 and #1056 = round 2's brief + round 2's refereed results + the full novelty report, so the
attempts saw the exact public frontier. Three attempts per problem, each with a lens: 1 avoid the crowd's first idea,
2 import a tool from another field, 3 build the ingredient the barriers say is missing. One referee per problem, then a
novelty check (#1060).

| problem | referee | best result | beyond the frontier? |
|---|---|---|---|
| #1060 | 3 sound | barrier theory for polynomial collision families: the top node is a cyclotomic norm form with no real or p-adic zero (Capelli); a quadratic or split top node forces a one-variable Bunyakovsky/Landau statement; every differing node positive definite; odd families need degree >= 4 | yes, all three (novelty: classical algebra, application to #1060 new; precursors only cubefree/affine and Mills 1953) |
| #1056 | sound, sound, gap | rank-2 barrier: two relations force at most 7 explicit positions (sharp at real primes), one explicit exception; all-rank bounds in a formal duplication calculus | yes for the rank-2 barrier; the all-rank one holds only in a model; the gap was a model omitting Legendre duplication |

**What it says.**
- Handing the attempts the novelty report worked: 5 of 6 answers sound and beyond everything public, against round 2
  where three of four problems' main results were already out.
- But all six went to the barrier target, whatever their lens. Barriers are the reachable kind of progress, and they are
  proof ideas in the limitative sense: #1060's says a polynomial-family disproof needs a Landau-type prime-values
  theorem, which explains why Yu's disproof had to assume Bateman–Horn; #1056's says unboundedness needs unboundedly many
  independent relations at one prime.
- The one constructive lead is #1056's duplication chains (F_x = F_2x = ... when 4^x = 1 mod p), which grow forced classes
  like 3r in the model.

**Next.** Round 4 without the barrier target: constructive progress only, seeded with the duplication-chain lead for
#1056, and for #1060 the reduction lemma (many coprime gadgets with one ratio) with sieve-built near-gadgets, which no
barrier above excludes.

## Step 7, round 4: constructive only (2026-12-30)

Same two problems, barriers excluded. #1060 aimed at sup f = infinity unconditionally; #1056 at K(p) >= 5 infinitely often
(duplication chains, counting over primes, free). One referee per problem: 6 of 6 sound.
- **#1060:** nothing infinite. A finite record: f(2^(P-1)·196560·∏M) = 2|M|+1 exactly for any set M of Mersenne primes with
  p >= 5, so an explicit n with f(n) = 101 from the 50 known ones (record: 52). Near-gadget supply by a descent search.
  Every attempt names the same wall: infinitude needs Mersenne- or Bunyakovsky-type prime values, which is what round 3's
  barrier predicts.
- **#1056:** one unconditional constructive statement, routine: for every M, a positive-density set of primes has at
  least M coincident factorial pairs (Chebotarev). Duplication chains hold on actual primes but need congruences nobody
  can supply infinitely often.

**Rounds 2-4 together.** 30 direct attempts, 28 sound. New beyond the public record: #1060's barrier theory (a
polynomial-family disproof needs a Landau-type prime-values theorem), #1056's rank-2 barrier, the f(n) = 11 and f(n) = 101
records, #677's constant. No open problem settled, and no unconditional constructive step on either core. On these two
problems the reachable progress is limitative; the constructive core sits exactly where the barriers say it must, on
prime values of nonlinear polynomials (#1060) and on many independent relations at one prime (#1056).

**Published (2026-12-30, the operator's OK):** the #1060 results above, as result 8 of
https://github.com/nkudeba/christmas-2026-result (folder `erdos-1060/`, commit 138dba4). The write-up re-proves the family count
by hand (Bang's theorem and two finite searches), credits the family to Suteu, and was refereed again before the push
(`open/round4/1060/PUB-REFEREE.md`, `PREPUB-NOVELTY.md`).
