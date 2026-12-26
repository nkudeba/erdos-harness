# A Wythoff-like game on a + b = 0 mod 3: every integer is attained

Subject: MathOverflow question 519988 (25 December 2026). Written the same evening by an AI session; status and checks at the end.

**Game.** Positions are pairs (a,b) of integers >= 0 with a + b divisible by 3. A move subtracts (3k,0), (0,3k), (2k,k) or (k,2k) with k >= 1, and the result
must again have no negative entry. The player who cannot move loses. S is the set of P-positions (the player to move loses). f(a,b) = (a-2b)/3, an integer because a - 2b = a + b - 3b.

**Theorem.** f is a bijection from S onto Z. More precisely, for every m >= 1 the value -m is attained at a P-position with an entry in {3m, 3m+1, 3m+2} or earlier
(smaller entry at most 3m+2).

## 1. The P-positions are found greedily

S is symmetric in a and b. A position is in S if and only if none of its options is in S.

**(1)** *Two different elements of S never have the same first entry, the same second entry, the same f(a,b), or the same f(b,a).* In each case they differ by a
multiple of one move vector (the congruence gives the 3 in the first two cases), so the larger one could move to the smaller one. In particular f is injective on S.

For b >= 0 let S_b be the set of elements of S whose smaller entry is < b, C_b the set of all their entries, V_b = f(S_b). By (1), S_b is finite. V_b also contains all f(y,x), by symmetry.

**(2)** *Let b not be in C_b. Let a be the least integer with a >= b, a + b = 0 mod 3, a not in C_b, f(a,b) not in V_b, f(b,a) not in V_b. Then (a,b) and (b,a) are the elements of S with
smaller entry b, and there are no others.*
Proof. Look at the options of (a,b). An option (a',b) with a' < b has smaller entry < b, and if it were in S then b would be in C_b. An option (a',b) with b <= a' < a violates one of the conditions, so it
shares an entry position or an f-value with an element of S_b, which is a different position; by (1) it is not in S. The options (a,b'), (a-2k,b-k), (a-k,b-2k) have second entry < b; if one were in S
it would be in S_b, so a would be in C_b, or f(a,b) in V_b, or f(b,a) in V_b. So no option is in S and (a,b) is in S. By (1) row b has no other element of S. QED

So we run through the *stages* b = 0, 1, 2, ...; stage b does nothing if b is in C_b, and otherwise adds the pair {b,a} of (2). Stage 0 adds (0,0).

## 2. The pairs have two types

**Lemma.** *Every pair added at a stage b >= 1 is of one of these types.*
- *Type Y: {y_n, x_n}, n = 1, 2, ..., numbered in the order of the stages y_1 < y_2 < ..., with x_n = 2 y_n + 3n. Its two f-values are n and -w_n, where w_n = y_n + 2n.*
- *Type Z_i, i in {0,1,2}: {3j+i, 3j+2i} with j >= 1, added at stage b = 3j+i. Its f-values are -j and -(j+i).*

*And (T): for every m >= 1, the value -m is in V after stage 3m+2.*

The f-values are direct: f(x_n,y_n) = n, f(y_n,x_n) = (y_n - 4y_n - 6n)/3 = -w_n; f(3j+2i,3j+i) = -j, f(3j+i,3j+2i) = -(j+i).

Two facts about gaps, from y_{n+1} >= y_n + 1 (put x_0 = y_0 = w_0 = 0):

**(3)** x_{n+1} - x_n >= 5 and w_{n+1} - w_n >= 3.

Proof of the lemma, by induction over the stages. Let b = 3m+i, 0 <= i <= 2, b not in C_b, and let everything hold for the earlier stages.

*Which pair is added.* For a >= b we have f(a,b) >= -b/3, so f(a,b) >= -m. By (T) for smaller values, -1, ..., -(m-1) are in V_b (stage 3(m-1)+2 < b). So a has f(a,b) = -m, m >= 1, which gives a = 2b - 3m = 3m+2i,
type Z_i; or f(a,b) >= 0. The values >= 0 in V_b are 0, ..., n-1, where n-1 is the number of type-Y pairs so far. If Z_i is not possible, the next candidate is f(a,b) = n, a = 2b+3n. It satisfies the conditions of (2): the
entries in C_b are at most b+1 for the types Z (3j+2i' = (3j+i') + i' <= b-1+2) and x_k = 2y_k+3k < 2b+3n for type Y; and -f(b,a) = b+2n is larger than every j+i' <= 3j+i' < b and every w_k = y_k+2k. So the pair is of type Y with y_n = b.

*Proof of (T) for m.* Suppose -m is not in V when stage 3m begins.

- **Stage 3m.** If 3m is not in C, then a = 3m satisfies (2) (f(a,b) = f(b,a) = -m is free) and Z_0 is added. So let 3m be in C. The larger entries of the types Z_1, Z_2 are 3j+2 and 3j+4, not divisible by 3. So **3m = x_k for some k**. By (3) no other
  number between 3m-4 and 3m+4 is any x.
- **Stage 3m+1.** If {3m+1, 3m+2} (type Z_1) is not added, then 3m+1 in C, or 3m+2 in C, or -(m+1) in V. None of them is an x. An entry 3m+1 = 3j+4 comes from Z_2 with j = m-1. An entry 3m+2 = 3j+2 would come from Z_1 with j = m, which would have used -m. The value -(m+1) is
  -(j+i) for Z_2 with j = m-1 (for Z_1 with j = m, and for j = m+1, it is too early or -m would be used), or m+1 = w_l. So there are two cases.
  - *Z_2 with j = m-1 was added*, at stage 3m-1. Then -(m-1) was free when stage 3m-3 began and Z_0 was not added there, so 3m-3 is an x, by the step "Stage 3m" for m-1. But 3m is an x too, against (3). Impossible.
  - So **m+1 = w_l for some l**.
- **Stage 3m+2.** Is {3m+2, 3m+4} (type Z_2) possible? 3m+2 and 3m+4 are not an x, and as entries of a type Z they would need j = m, which would have used -m. The value -(m+2) is not a -w, by (3), since m+1 is a w; and as -(j+i) it would need j = m or a later stage. So
  all conditions of (2) hold with f(a,b) = -m, the least possible value, and Z_2 is added. Now -m is in V. QED

## 3. End of the proof

By (T) every negative integer is a value of f on S, and f(0,0) = 0. The positive values are the numbers n of the type-Y pairs, so it remains to see that there are infinitely many of these.
Suppose there are finitely many. Then there are finitely many x, so for all large m the number 3m is not an x, hence not in C when stage 3m begins (the larger entries of Z_1 and Z_2 are not divisible by 3), and stage 3m
adds a pair, which must be Z_0. So -m is in V before stage 3m+1, and no Z_1 or Z_2 with j = m is ever added. Hence for large m the number 3m+1, which could be in C only as an x or as the larger entry of Z_2 with j = m-1, is not in C,
and stage 3m+1 adds a pair that is not of type Z_1, so of type Y. Contradiction. With (1), f is a bijection from S onto Z. QED

## 4. Status and checks

- `check_game.py` plays the game out from the rules alone and tests every claim above: the types, both f-values, the gaps (3), (T), and the two reasons for being late.
- Found with a computer: the experiment showed that -m always appears at stage 3m, 3m+1 or 3m+2, and the proof followed from that.
- Not reviewed by a mathematician.
