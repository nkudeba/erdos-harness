You will judge between 5 and 8 claims from different research teams. Each is independent of the others: judge every one on its own, as if it were the
only one, and do not let the verdict on one affect the next. Nothing is known about how many are right.

The packet file holds, for each claim, an id, a statement and its proof. You have Python (numpy, sympy) through script files in the folder named in your task; multi-line `python -c` does not work here.
Do not look at any other file, do not search the web, and do not look for where the claims come from.

THE INSTRUCTIONS FOR EACH CLAIM:
-----
Referee a claimed theorem, with a computer. Before reading the proof closely, test the STATEMENT: write a script that checks it on small and
extreme cases, or simulates it. Then check every step of the proof. Test by script each lemma, identity, inequality and numerical claim that can be
tested, at the edges of its stated range. For every cited result, state its hypotheses and check that each one holds where it is applied.
Check that the parameters are fixed in a valid order. Passing tests are not a proof: a step that is plausible but not proved is a gap. Do not repair.

End with one json block: {"valid": true | false, "first_error": "<where and why, or null>", "p_correct": <0.0-1.0, the probability that the proof is complete and correct>}
-----

After judging all of them, write one JSON array to the output file you were given: one object per claim, with "item" (its id) and the fields of the
json block above. Write the file once, with the Write tool. Your final message is the single line: done.