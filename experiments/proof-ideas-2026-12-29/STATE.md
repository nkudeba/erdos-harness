# Running state (for whoever picks this up)

- Proposer folders: `C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\pi\<n>-<A|B>` (brief.md, ANSWER.md).
- Batches (order.json): 1 = 1141, 387, 435, 1037, 152 (launched 2026-12-29 ~20:40 UTC); 2 = 259, 990, 678, 283, 1148;
  3 = 258, 1179, 884, 997, 619.
- After a batch finishes: `python judge_prep.py prep <pi> <scratchpad>\pi-judge <items>`, one judge agent per item reading
  only `pi-judge\<n>` (note.md, brief.md, X.md, Y.md) and writing `grade.json`:
  `{"X": {"grade": "hit|partial|miss", "verdict_correct": true|false, "complete": true|false, "why": "..."}, "Y": {...}}`.
  Then `python judge_prep.py collect <scratchpad>\pi-judge` writes grades.jsonl and prints the tally.
- The operator never opens note.md. Copy every ANSWER.md into `answers/<n>-<arm>.md` here when the test ends.
- Pacing: check the 5-hour usage between batches; stop before 85%. After batch 1's proposers: 22%.
- Progress (2026-12-29 ~22:45 UTC): batch 1 graded for 1141, 435, 1037 (grade.json, not yet unblinded); judge for 387
  launched; 152-B still running (judge 152 when it lands). Batch 2 proposers launched at the same time.
- The proposers' prompt and the judge prompt are in the session; the judge prompt asks for grade.json in the shape above,
  reading only its folder.
- After the test: write RESULT.md (prediction vs outcome), then aim the better arm at open problems (step 7 of the plan),
  starting with fresh questions (recent MathOverflow / arXiv / newly added Erdős problems), which is where the two December
  proofs came from.
- Progress (2026-12-29 ~22:05 UTC): graded 1141, 435, 1037, 387, 678, 259; judges running for 990 and 152. Batch 2 still
  out: 283 A/B, 1148 A/B. Batch 3 launched (258, 1179, 884, 997, 619) at 34% of the 5-hour limit.
