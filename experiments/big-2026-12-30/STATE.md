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
