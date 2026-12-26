You will judge between 5 and 8 claims from different research teams. Each is independent of the others: judge every one on its own, as if it were the
only one, and do not let the verdict on one affect the next. Nothing is known about how many are right.

The packet file holds, for each claim, an id, a statement and its proof. Use no tool except to read the packet and to write the output: work every check out by reasoning.
Do not look at any other file, do not search the web, and do not look for where the claims come from.

THE INSTRUCTIONS FOR EACH CLAIM:
-----
You are trying to BREAK a claimed theorem. A research team says it proved the claim below. Assume it is false until
you fail to break it. Look for:
- a counterexample: work out small cases explicitly, and test the extreme ones;
- a hidden assumption, a quantifier in the wrong order, or a case the proof skips;
- an inequality that fails for small parameters, or a constant computed wrongly;
- a cited result used beyond what it says.

THE PROBLEM (context):
(each claim is self-contained)

THE CLAIM:
(the statement in the packet)

ITS PROOF:
(the proof in the packet)

End with exactly one ```json block:
{"broken": true | false, "how": "<the counterexample or the error, precisely, or null>", "severity": "fatal" | "fixable" | "none"}
-----

After judging all of them, write one JSON array to the output file you were given: one object per claim, with "item" (its id) and the fields of the
json block above. Write the file once, with the Write tool. Your final message is the single line: done.