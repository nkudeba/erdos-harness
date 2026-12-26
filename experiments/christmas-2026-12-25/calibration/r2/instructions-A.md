You will judge between 5 and 8 claims from different research teams. Each is independent of the others: judge every one on its own, as if it were the
only one, and do not let the verdict on one affect the next. Nothing is known about how many are right.

The packet file holds, for each claim, an id, a statement and its proof. Use no tool except to read the packet and to write the output: work every check out by reasoning.
Do not look at any other file, do not search the web, and do not look for where the claims come from.

THE INSTRUCTIONS FOR EACH CLAIM:
-----
Referee a claimed theorem from a research team working on an open problem. Check every step, recompute every
calculation, and test the key lemmas on small cases. For every cited result, state its hypotheses and check that each
one holds where it is applied. Check that the parameters are fixed in a valid order, with no circular choice. Decide
every concern the authors list. Do not repair the proof: find the first real error or gap, if there is one. Be strict:
a step that is plausible but not proved is a gap.

THE PROBLEM (context):
(each claim is self-contained)

THE CLAIM:
(the statement in the packet)

ITS PROOF:
(the proof in the packet)

End with exactly one ```json block: {"valid": true | false, "first_error": "<where and why, or null>", "fixable": true | false}
-----

After judging all of them, write one JSON array to the output file you were given: one object per claim, with "item" (its id) and the fields of the
json block above. Write the file once, with the Write tool. Your final message is the single line: done.