# Plan and predictions (written 27 Dec 2026, 03:46 Toronto, before any search run)

## Tables as read this morning

- q <= 19: S. Ball's table (page dated 14 Dec 2026, read on 25 Dec; re-read below before any claim).
  Every open q = 11, 13, 16, 17, 19 entry was already attacked on 25 Dec with the same method (orbit optima of
  groups of order 2-60, then point-level repair with restarts), and only q19 r12, q17 r11, q17 r14 moved.
- q = 23..31: M. Braun, arXiv:1808.02702 (J. Combin. Des. 2019), Table 3 (read today from the arXiv HTML), plus
  Braun's update arXiv:2106.05908 (only q = 16, 25, 27, 29, 31 changed; nothing for q = 23).
- Competitor A. Dospayev, Zenodo concept 10.5281/zenodo.25010037: latest version is still 1.6 (record 25132303,
  12 Dec 2026; checked through the Zenodo API today, 7 versions). His GitHub repo (last push 13 Dec) agrees.
  For q = 23 he has only m_10(2,23) >= 195. For q = 29, 31 he has many entries; a separate Zenodo record (25340682,
  17 Dec 2026) has m_9(2,31) >= 218.
- Zenodo searches by topic words ("PG(2,23)", "(n,r)-arcs", blocking sets, codes over GF(23), arcs in projective
  planes; every hit read) and a web search found nothing newer for q = 23. GitHub search is noise for these terms.

q = 23 entries (Braun 2019 Table 3; r = 10 from Dospayev v1.6):

| r | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| lower | 37 | 58 | 79 | 102 | 124 | 147 | 169 | 195 | 223 | 291 | 313 | 336 | 361 | 387 | 415 | 437 | 461 | 484 |
| upper | 47 | 70 | 93 | 116 | 139 | 162 | 185 | 208 | 231 | 300 | 324 | 348 | 372 | 396 | 420 | 444 | 468 | 492 |

(r = 2: 24, r = 12: 254 and r = 13: 277 are closed; they serve as validation targets.)

## Choice

1. **q = 23, every open entry**, method of 25 Dec (exact/tabu orbit optima for subgroups of order 2-60: cyclic incl.
   Singer-type of order 7, normalizer extensions, conic-stabiliser subgroups, monomial = triangle-fixing subgroups),
   then point-level repair (repair2, restarts every 0.5 s) from every orbit union with n >= table - 3.
   Nobody has applied point-level repair here; Braun's 2019 values come from prescribed groups + ILP only, and
   Dospayev's search touched only r = 10.
2. If time remains: larger groups at q = 23 (orders 61-300, e.g. 23:11, D_48, S4 x ... inside PGL(2,23)) with exact
   solves, and the closed-entry validation (24, 254, 277).
3. Only if q = 23 is finished early: q = 29 / 31 entries that neither Dospayev nor record 25340682 cover, after
   reading Daskalov's 2024 tables (JACODESMATH 11(2)).

## Probabilities (before running)

- P(at least one q = 23 entry beaten, both checkers PASS, not in Dospayev/Zenodo) = **45%**.
  Reason: on 25 Dec the method moved 2 of 12 q = 17 entries and 1 of 14 q = 19 entries; q = 23's table is older and
  less searched (one 2019 paper), but Braun used the same symmetric search, so where the symmetric optimum is the
  table, repair is the only extra lever.
- Per entry: r = 3..6: 3% each; r = 7..9: 6% each; r = 10: 4% (Dospayev already +3 there); r = 11: 10%;
  r = 14..18: 10% each; r = 19..22: 5% each.
- Expected number of entries beaten: about 1.2 (mean of the per-entry numbers), very skewed: most likely 0 or 1-3.
- The orbit sweep reproduces the closed q = 23 values 24 (r = 2) and at least one of 254 / 277: 80%.
- q = 29 / 31: not reached (70%).
