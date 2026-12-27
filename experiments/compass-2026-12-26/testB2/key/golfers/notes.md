# golfers: notes for reviewers (not shown to proposers)

## The pack
- Instance `{"g": g, "s": s}`, 6 <= s <= 10, g >= s, g*s players in [size, 2 size) (train 60, 120, 240; held 350, 450, so
  at most 899 players). Two of every twelve instances have g a prime power (where the affine construction applies), the
  rest not. Excluded: g = 1 mod (s - 1).
- Mark (w - 1)/(W - 1), W = floor((g s - 1)/(s - 1)) the counting bound. Check: each week a partition into g groups of s,
  all pairs distinct (set of pair codes). 0.07 s at 894 players; certificates under 0.7 MB.
- Decoys: g < s (only one week possible, so every certificate scores 0).
- Known: 01 randomized greedy week by week (fail-first choice of leader and partners, restart the week when stuck, stop
  when the 1.6 s budget runs out on a week); 02 affine construction over GF(g) (g weeks, g + 1 when g = s) then the same
  greedy. Gate: 01 0.33-0.45, 02 0.43-0.51; leftover 0.57 / 0.53 / 0.54 (train), 0.49 / 0.52 (held).
- At the largest held sizes the greedy is close to saturated (e.g. 150x6: 93 weeks in 1.6 s, 97 in 6 s); a faster rewrite
  of it gains about 2% of W there, nothing at smaller sizes.

## Why these instances (and not s = 3, 4, 5)
The counting bound W is reached by known designs in whole families, which would break "1 beyond the literature":
- s = 3: Kirkman triple systems (v = 3 mod 6, Ray-Chaudhuri-Wilson 1971) and nearly Kirkman systems (v = 0 mod 6, v >= 18)
  reach W for every v >= 18.
- s = 4: resolvable (v, 4, 1)-BIBDs (v = 4 mod 12, Hanani-Ray-Chaudhuri-Wilson) and 4-RGDDs of types 3^u and 2^u reach W
  for nearly all v.
- s = 5: resolvable (v, 5, 1)-BIBDs exist for v = 5 mod 20 with finitely many possible exceptions; the status of 5-RGDDs
  for the other residues was unclear to me, so s = 5 was left out.
- For any s, g = 1 mod (s - 1) is the residue where v = g s = s mod s(s-1), i.e. a resolvable BIBD would meet W (this also
  removes the affine geometries AG(n, q) with s = q, v = q^n).
For 6 <= s <= 10 and the other residues, W needs resolvable GDDs / resolvable packings with block size >= 6, which are rare;
for g = s not a prime power, w weeks give w - 2 MOLS of order s, so 6x6 is at most 3 weeks and 10x10 has 4 known (W = 7, 11).
I am fairly but not fully sure no family reaches W on a noticeable share of these instances; a reviewer with the Handbook
(resolvable designs and RGDD tables) should check s = 6..10.

## Stronger methods (the room)
- Resolvable transversal designs from s - 1 MOLS of order g: MacNeish products when every prime-power factor of g is
  >= s (e.g. g = 56, 63, 72, 77, 88, 91, 99, 117, 143), Wilson-type MOLS otherwise: g weeks instead of greedy's ~0.4 W.
- After g TD weeks, the W - g remaining weeks need a resolvable packing of each group (s | g needed): recursion on the
  same problem SGP(g/s, s), resolvable designs, frames.
- Resolvable GDDs, Kirkman-type frames, affine geometry pieces; local search (Dotu-Van Hentenryck tabu, Harvey's tables
  for g, s <= 10; Triska-Musliu SAT/greedy initialisation) for a few more weeks.

## Estimate
A strong proposer in one try: MOLS/TD for non-prime-power g where MacNeish allows it, plus the greedy; or a better local
search. Perhaps +0.05 to +0.15 mean mark; leftover stays near 0.4. SAT is hopeless at 350+ players.
