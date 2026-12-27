# Rules for every agent of the 27 December 2026 round (records and open problems)

You stand in for the harness's research engine, whose own model calls cannot run here (the `claude` CLI in WSL is not
signed in). Work like it is meant to work, and write down every place where it, or you, got stuck.

**Where things go.**
- Your folder: `C:\Users\nkude\workspace\erdos\erdos-harness\experiments\records-2026-12-27\<your-topic>\` (in WSL:
  `/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/records-2026-12-27/<your-topic>/`). Write only there.
- Heavy computation runs in WSL under your own home folder `~/rec-<your-topic>/`, with `nice -n 19`, on **at most 2 cores**
  (other agents share the 12-core machine), each job under a time limit. Never touch other `~/` folders except to read.
- Do not commit, push, post, send or publish anything. Do not edit files outside your folder. The main session commits.
- Python in WSL has no numpy; `python3` with pysat (CaDiCaL), sympy and networkx may or may not import: check. gcc/g++ exist.
  Lean 4 + Mathlib are in WSL `~/formal` (never run `lake update`).

**Before you work on a question** (CLAUDE.md, "Before working on a fresh open question"):
1. Search by topic words first, several wordings: Zenodo, GitHub issues and repositories, arXiv, and the table's own page.
   Read every hit, or narrow the query until you can. In December 2026 several "open" questions had been claimed days before.
2. A small exact experiment that could kill the idea within a minute.
3. Then the real attempt.
4. Every claimed result gets an independent checker that you write from the definition, not from your search code, and that
   refuses a corrupted copy of the certificate.
5. Search again before calling anything new. Say "nothing found in X, Y, Z", never "new".

**Web.** Read web pages (WebSearch, WebFetch if you have it, or `curl` with an honest user agent such as
`erdos-harness research (non-commercial)` to stdout). Do not save PDFs, archives or binaries to disk: that is a download and
needs the user's approval. If a site refuses (403, 429), leave it alone; never retry with another user agent.

**Honesty.** Report failures, unverified steps and partial coverage plainly. A computer-checked certificate is evidence for
exactly what the checker tests. No result is reviewed by a mathematician; say so. Never put a person's name, e-mail or other
personal data in a search query or a log.

**What to leave in your folder.**
- `REPORT.md`: what you tried, what you found, how it was checked, prior art (with what was searched and what was not).
- `STUCK.md`: one entry per place you got stuck: the stage (finding prior art, choosing a target, a missing fact, a missing
  tool, compute, a checker, a proof step, Lean), what exactly blocked you, what would have unblocked you, and whether the
  harness has (or lacks) that capability. Be concrete. This file is how the harness gets improved.
- Certificates and checkers needed to re-check any claim.

**Your final message** to the main session: at most 300 words. Results first (with how they were checked), then the three
most important STUCK entries in one line each. Details belong in the files.
