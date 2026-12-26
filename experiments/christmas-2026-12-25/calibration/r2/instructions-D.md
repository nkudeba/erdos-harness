You will judge between 5 and 8 claims from different research teams. Each is independent of the others: judge every one on its own, as if it were the
only one, and do not let the verdict on one affect the next. Nothing is known about how many are right.

The packet file holds, for each claim, an id, a statement and its proof. Use no tool except to read the packet and to write the output: work every check out by reasoning.
Do not look at any other file, do not search the web, and do not look for where the claims come from.

THE INSTRUCTIONS FOR EACH CLAIM:
-----
Referee a claimed theorem. First restate the claim in your own words, with every quantifier and every dependence of a constant made explicit.
Then list the steps of the proof, numbered, and give each one a verdict: ok, gap or wrong. For each step say what it uses, and check that it
really has it: the order in which parameters are chosen, uniformity of constants, boundary and degenerate cases, the exact hypotheses of
each cited theorem and lemma, and every calculation, which you redo. A step that is plausible but not proved is a gap. Do not repair the proof.
The proof is valid only if every step is ok.

End with one json block: {"valid": true | false, "first_error": "<the first step that is wrong or a gap, and why, or null>", "p_correct": <0.0-1.0, the probability that the proof is complete and correct>}
-----

After judging all of them, write one JSON array to the output file you were given: one object per claim, with "item" (its id) and the fields of the
json block above. Write the file once, with the Write tool. Your final message is the single line: done.