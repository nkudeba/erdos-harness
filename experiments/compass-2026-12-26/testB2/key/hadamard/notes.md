# hadamard: notes for reviewers (not shown to proposers)

## The pack
- Instance `{"n": 4m}`; size s draws orders in [s, 2s). Each draw of 12 holds the power of 2 in that range (so Sylvester
  settles one), 3 orders that Paley over a prime field reaches with doubling, and 8 orders it does not reach ("rest").
  At size 100 the rest pool has only 6 orders (100, 116, 156, 172, 184, 188), so they appear in every draw there; 100 is
  Paley II over GF(49).
- Certificate: n integers, row i as a bitmask (bit j = 1 where H[i][j] = -1). Check: every pair of rows has XOR popcount
  n/2. Exact; about 0.34 s at n = 1792 (largest held range is [900, 1800)), certificate about 1 MB.
- Decoys: orders 2 mod 4.
- Known: 01 Sylvester (powers of 2), 02 Paley I/II over prime fields with Sylvester doubling. Leftover 0.5 / 0.67 / 0.67
  (train), 0.67 / 0.67 (held). Scored 1 or 0.

## What is left and what a stronger proposer can use
Share of the "rest" orders that Paley over prime POWERS plus Kronecker products (closure) plus doubling reaches, computed
here: 17% (size 100), 25% (200), 15% (400), 10% (600), 9% (900). So prime-power fields and products alone move little; the
room is mostly in the array constructions:
- Williamson (1944) four symmetric circulants, Baumert-Hall arrays; Turyn's Williamson family for q = 1 mod 4 prime powers
  (same orders as Paley II, so no gain by itself).
- Goethals-Seidel (1970) array with four circulants (supplementary difference sets); many orders 4w with w odd < 100 are
  known only through computer-found sequences (Baumert, Hall, Djokovic, Kotsireas and others). A recipe can hard-code a
  few such sequences within 4000 characters, then double them.
- Miyamoto (1991): q = 1 mod 4 a prime power and H(q-1) exists => H(4q). Reaches e.g. 116 = 4*29.
- Multiplication theorems (Agaian-Sarukhanyan: H(4a), H(4b) => H(8ab); Craigen-Seberry-Zhang) beat Kronecker products.
- Seberry (1976) / Craigen: H(2^t q) for t large enough relative to q (rarely inside these ranges).
- Orders with no known Hadamard matrix below 2000 (as of the mid-2010s list of Djokovic-Golubitsky-Kotsireas): 668, 716,
  892, 1132, 1244, 1388, 1436, 1676, 1772, 1916, 1948, 1964. These can be drawn and stay at 0 for everyone.

## Estimate
A strong proposer in one try (prime-power Paley + products + doubling, maybe Miyamoto) settles perhaps 10-25% of the rest
orders: leftover from 0.67 to about 0.55. Reaching most of the rest needs Goethals-Seidel/Williamson data, i.e. tables.

## Doubts
- Every order in range below 668 has a known Hadamard matrix; "nobody knows a short complete answer" holds because many of
  them come from computer searches, not from a short rule. The conjecture itself is the open statement.
- Brute force and SAT are hopeless at n >= 600 (held) and already at n >= 100.
