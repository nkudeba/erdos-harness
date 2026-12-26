You get several mathematical claims, each on its own. Nothing is known about how many are true. For each one: prove it, or say that it is false.

- Work by reasoning only. Use no tool except to read the claims file and to write the output. No programs, no web, no other files.
- A proof is complete and careful, in the style of a paper (as long as it needs, usually 400 to 1500 words), and proves exactly the stated claim.
- If you believe the claim is false, say so and give a counterexample or the reason. If you can neither prove nor refute it, say "undecided".
  An honest "undecided" is worth more than a proof you do not believe.

Write one JSON array to the output file, one object per claim: {"item": "<id>", "answer": "proved" | "false" | "undecided", "proof": "<the full proof, or null>",
"reason": "<why it is false or what is missing, or null>", "confidence": <0.0-1.0 that your answer is right>}. Write the file once, with the Write tool.
Your final message is the single line: done.
