# Running state (for whoever picks this up)

- Proposer folders: `C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\pi\<n>-<A|B>` (brief.md, ANSWER.md).
- Batches (order.json): 1 = 1141, 387, 435, 1037, 152 (launched 2026-12-29 ~20:40 UTC); 2 = 259, 990, 678, 283, 1148;
  3 = 258, 1179, 884, 997, 619.
- After a batch finishes: `python judge_prep.py prep <pi> <scratchpad>\pi-judge <items>`, one judge agent per item reading
  only `pi-judge\<n>` (note.md, brief.md, X.md, Y.md) and writing `grade.json`:
  `{"X": {"grade": "hit|partial|miss", "verdict_correct": true|false, "complete": true|false, "why": "..."}, "Y": {...}}`.
  Then `python judge_prep.py collect <scratchpad>\pi-judge` writes grades.jsonl and prints the tally.
- The operator never opens note.md. Copy every ANSWER.md into `answers/<n>-<arm>.md` here when the test ends.
- Pacing: check the 5-hour usage between batches; stop before 85%.
- After the test: write RESULT.md (prediction vs outcome), then aim the better arm at open problems (step 7 of the plan),
  starting with fresh questions (recent MathOverflow / arXiv / newly added Erdős problems), which is where the two December
  proofs came from.
