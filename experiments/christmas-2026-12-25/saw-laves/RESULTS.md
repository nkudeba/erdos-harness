# Self-avoiding walks on the eight Laves lattices: certified bounds

Status 2026-12-25 21:07. Bounds on the connective constant mu.

## Certified bounds

The published bounds are those of S. E. Alm, J. Phys. A 38 (2005) 2055-2080. I read them in Table 4.1 of R. Parviainen's thesis (Uppsala 2004,
uu.diva-portal.org, diva2:164546), not in Alm's paper. The text columns of that table are shifted against each other; the rows are identified by their
order and by the square lattice row (2.62006, 2.67920). The bounds here **improve on the bounds we found**. A failed search does not show that nothing better exists.

| Lattice | Published bounds | Estimate | **Certified upper bound** | Exact fraction | K, H, A | States | Share of the gap to the estimate closed |
|---|---|---|---|---|---|---|---|
| D(3^2,4,3,4) Cairo | 2.09257 to 2.16832 | 2.132 | **2.1535751** | 21535751/10000000 | 30, 9, 4 | 6,286,145 | 41% |
| D(3^3,4^2) prismatic pentagonal | 2.11289 to 2.18672 | 2.152 | **2.1752522** | 10876261/5000000 | 28, 9, 4 | 5,396,360 | 33% |
| D(3^4,6) floret | 2.15481 to 2.23507 | 2.193 | **2.2180058** | 11090029/5000000 | 26, 9, 4 | 3,130,238 | 41% |
| D(3,4,6,4) deltoidal trihexagonal | 2.69342 to 2.82818 | 2.763 | **2.7980406** | 13990203/5000000 | 22, 6, 4 | 8,703,242 | 46% |
| D(3,6,3,6) dice | 2.70423 to 2.81774 | 2.761 | **2.7993425** | 1119737/400000 | 22, 6, 4 | 5,271,986 | 32% |
| D(4,8^2) tetrakis square | 4.30471 to 4.56537 | 4.442 | **4.5184299** | 45184299/10000000 | 17, 4, 4 | 5,225,281 | 38% |
| D(4,6,12) kisrhombille | 4.46305 to 4.78723 | 4.624 | **4.7146779** | 47146779/10000000 | 15, 4, 4 | 2,912,719 | 44% |
| D(3,12^2) triakis triangular | 5.37715 to 5.79621 | 5.595 | **5.7017833** | 57017833/10000000 | 14, 4, 4 | 762,388 | 47% |

The estimates are the ones quoted with the old bounds; nothing here depends on them. Checker for this table: `check_cw.cpp`.

### Lower bounds from bridges

Two separate counting programs, then an exact inequality (proof and commands below). These do not use statement (E).

| Lattice | Published lower bound | **Certified lower bound** | Exact fraction | Longest bridge N | Better than the published one? |
|---|---|---|---|---|---|
| D(3^2,4,3,4) Cairo | 2.09257 | **2.0936333** | 20936333/10000000 | 35 | yes |
| D(3^3,4^2) prismatic pentagonal | 2.11289 | **2.1137769** | 21137769/10000000 | 34 | yes |
| D(3^4,6) floret | 2.15481 | not computed |  |  | no, the published bound stands |
| D(3,4,6,4) deltoidal trihexagonal | 2.69342 | **2.6947504** | 1684219/625000 | 25 | yes |
| D(3,6,3,6) dice | 2.70423 | not computed |  |  | no, the published bound stands |
| D(4,8^2) tetrakis square | 4.30471 | not computed |  |  | no, the published bound stands |
| D(4,6,12) kisrhombille | 4.46305 | **4.4717456** | 2794841/625000 | 18 | yes |
| D(3,12^2) triakis triangular | 5.37715 | **5.3839201** | 53839201/10000000 | 16 | yes |

A row "not computed" means that no count was finished when this file was written. A run that ends later writes its line to `logs/lower.txt`, not here.

### "Plain" upper bounds

These use only vertices that the walk has visited, so they do not need the theorem on extendable walks (statement (E) below).

| Lattice | Published | Plain upper bound | Exact fraction | K, H, A | States |
|---|---|---|---|---|---|
| D(3^2,4,3,4) Cairo | 2.16832 | 2.1609107 | 21609107/10000000 | 24, 10, 4 | 2,350,303 |
| D(3^3,4^2) prismatic pentagonal | 2.18672 | 2.1804754 | 10902377/5000000 | 24, 10, 4 | 2,786,363 |
| D(3^4,6) floret | 2.23507 | 2.2260336 | 1391271/625000 | 22, 9, 4 | 2,299,780 |
| D(3,4,6,4) deltoidal trihexagonal | 2.82818 | 2.8083428 | 7020857/2500000 | 18, 6, 4 | 858,489 |
| D(3,6,3,6) dice | 2.81774 | 2.8051302 | 14025651/5000000 | 20, 6, 4 | 2,237,402 |
| D(4,8^2) tetrakis square | 4.56537 | 4.5279310 | 4527931/1000000 | 15, 4, 4 | 912,572 |
| D(4,6,12) kisrhombille | 4.78723 | 4.7375804 | 11843951/2500000 | 12, 4, 4 | 195,098 |
| D(3,12^2) triakis triangular | 5.79621 | 5.7033970 | 5703397/1000000 | 14, 4, 4 | 894,987 |

### Certificates kept in `certs/`, output of both checkers

The large certificates are too big for the slow Python checker, so both checkers together cover these smaller ones. Each of them already beats the published bound.

| Certificate | Published | `check_cw` (C++) | `check_small.py` (Python) |
|---|---|---|---|
| D33434-K18-H8-A4 | 2.16832 | ACCEPTED, 32,111 states, mu <= 21661161/10000000 = 2.1661161 | ACCEPTED: mu <= 21661161/10000000 = 2.1661161 |
| D33434-K20-H8-A4-plain | 2.16832 | ACCEPTED, 171,934 states, mu <= 21668649/10000000 = 2.1668649 | ACCEPTED: mu <= 21668649/10000000 = 2.1668649 |
| D33344-K20-H8-A4 | 2.18672 | ACCEPTED, 106,048 states, mu <= 21833851/10000000 = 2.1833851 | ACCEPTED: mu <= 21833851/10000000 = 2.1833851 |
| D33344-K20-H8-A4-plain | 2.18672 | ACCEPTED, 200,583 states, mu <= 21864649/10000000 = 2.1864649 | ACCEPTED: mu <= 21864649/10000000 = 2.1864649 |
| D33336-K16-H8-A4 | 2.23507 | ACCEPTED, 34,566 states, mu <= 5579119/2500000 = 2.2316476 | ACCEPTED: mu <= 5579119/2500000 = 2.2316476 |
| D33336-K18-H8-A4-plain | 2.23507 | ACCEPTED, 166,776 states, mu <= 22335963/10000000 = 2.2335963 | ACCEPTED: mu <= 22335963/10000000 = 2.2335963 |
| D3464-K14-H6-A4 | 2.82818 | ACCEPTED, 38,238 states, mu <= 2817787/1000000 = 2.8177870 | ACCEPTED: mu <= 2817787/1000000 = 2.8177870 |
| D3464-K14-H6-A4-plain | 2.82818 | ACCEPTED, 44,420 states, mu <= 28214213/10000000 = 2.8214213 | ACCEPTED: mu <= 28214213/10000000 = 2.8214213 |
| Dkagome-K16-H5-A4 | 2.81774 | ACCEPTED, 51,454 states, mu <= 28120567/10000000 = 2.8120567 | ACCEPTED: mu <= 28120567/10000000 = 2.8120567 |
| Dkagome-K16-H5-A4-plain | 2.81774 | ACCEPTED, 78,905 states, mu <= 14079021/5000000 = 2.8158042 | ACCEPTED: mu <= 14079021/5000000 = 2.8158042 |
| D488-K11-H3-A4 | 4.56537 | ACCEPTED, 13,139 states, mu <= 45593877/10000000 = 4.5593877 | ACCEPTED: mu <= 45593877/10000000 = 4.5593877 |
| D488-K11-H3-A4-plain | 4.56537 | ACCEPTED, 14,181 states, mu <= 22802043/5000000 = 4.5604086 | ACCEPTED: mu <= 22802043/5000000 = 4.5604086 |
| D4612-K9-H3-A4 | 4.78723 | ACCEPTED, 6,870 states, mu <= 23864231/5000000 = 4.7728462 | ACCEPTED: mu <= 23864231/5000000 = 4.7728462 |
| D4612-K9-H3-A4-plain | 4.78723 | ACCEPTED, 7,456 states, mu <= 47755659/10000000 = 4.7755659 | ACCEPTED: mu <= 47755659/10000000 = 4.7755659 |
| D31212-K10-H3-A4 | 5.79621 | ACCEPTED, 12,279 states, mu <= 57432591/10000000 = 5.7432591 | ACCEPTED: mu <= 57432591/10000000 = 5.7432591 |
| D31212-K10-H3-A4-plain | 5.79621 | ACCEPTED, 13,790 states, mu <= 57443779/10000000 = 5.7443779 | ACCEPTED: mu <= 57443779/10000000 = 5.7443779 |
| square-K14-H6-A4 | 2.67920 | ACCEPTED, 4,986 states, mu <= 5384067/2000000 = 2.6920335 | ACCEPTED: mu <= 5384067/2000000 = 2.6920335 |
| honeycomb-K24-H8-A4 | 1.84776 (exact) | ACCEPTED, 15,442 states, mu <= 3742443/2000000 = 1.8712215 | ACCEPTED: mu <= 3742443/2000000 = 1.8712215 |

Square and honeycomb are validation runs, not improvements.

### `check_cw` on the large certificates

```
D33434-K30-H9-A4
  ACCEPTED: M x <= lambda x holds for all 6286145 states (13420271 steps, 1039095 refused); mu <= 21535751/10000000 = 2.1535751
D33434-K24-H10-A4-plain
  ACCEPTED: M x <= lambda x holds for all 2350303 states (4554261 steps, 0 refused); mu <= 21609107/10000000 = 2.1609107
D33344-K28-H9-A4
  ACCEPTED: M x <= lambda x holds for all 5396360 states (11686553 steps, 838611 refused); mu <= 10876261/5000000 = 2.1752522
D33344-K24-H10-A4-plain
  ACCEPTED: M x <= lambda x holds for all 2786363 states (5550858 steps, 0 refused); mu <= 10902377/5000000 = 2.1804754
D33336-K26-H9-A4
  ACCEPTED: M x <= lambda x holds for all 3130238 states (7055586 steps, 457561 refused); mu <= 11090029/5000000 = 2.2180058
D33336-K22-H9-A4-plain
  ACCEPTED: M x <= lambda x holds for all 2299780 states (4753871 steps, 0 refused); mu <= 1391271/625000 = 2.2260336
D3464-K22-H6-A4
  ACCEPTED: M x <= lambda x holds for all 8703242 states (25037962 steps, 2131724 refused); mu <= 13990203/5000000 = 2.7980406
D3464-K18-H6-A4-plain
  ACCEPTED: M x <= lambda x holds for all 858489 states (2311641 steps, 0 refused); mu <= 7020857/2500000 = 2.8083428
Dkagome-K22-H6-A4
  ACCEPTED: M x <= lambda x holds for all 5271986 states (14357475 steps, 2423952 refused); mu <= 1119737/400000 = 2.7993425
Dkagome-K20-H6-A4-plain
  ACCEPTED: M x <= lambda x holds for all 2237402 states (5527885 steps, 0 refused); mu <= 14025651/5000000 = 2.8051302
D488-K17-H4-A4
  ACCEPTED: M x <= lambda x holds for all 5225281 states (23296537 steps, 3013325 refused); mu <= 45184299/10000000 = 4.5184299
D488-K15-H4-A4-plain
  ACCEPTED: M x <= lambda x holds for all 912572 states (3804460 steps, 0 refused); mu <= 4527931/1000000 = 4.5279310
D4612-K15-H4-A4
  ACCEPTED: M x <= lambda x holds for all 2912719 states (13871933 steps, 1981574 refused); mu <= 47146779/10000000 = 4.7146779
D4612-K12-H4-A4-plain
  ACCEPTED: M x <= lambda x holds for all 195098 states (856735 steps, 0 refused); mu <= 11843951/2500000 = 4.7375804
D31212-K14-H4-A4
  ACCEPTED: M x <= lambda x holds for all 762388 states (5080701 steps, 748252 refused); mu <= 57017833/10000000 = 5.7017833
D31212-K14-H4-A4-plain
  ACCEPTED: M x <= lambda x holds for all 894987 states (5485018 steps, 0 refused); mu <= 5703397/1000000 = 5.7033970
```

## Check the Cairo bound yourself

The first milestone, mu(D(3^2,4,3,4)) <= 2.1661127 (published: 2.16832), has its original certificate in `certs/D33434-milestone.cert`
(32,111 states, 385,428 bytes, made at 04:20 after both corrections). Start in this folder.

```
# 1. Windows, slow checker, exact fractions, about 2 minutes
python check_small.py certs/D33434-milestone.cert lattices/D33434.txt D33434
#    expect: ACCEPTED: mu <= 21661127/10000000 = 2.1661127

# 2. WSL, C++ checker, a few seconds (last number = threads)
g++ -O2 -march=native -std=c++17 -o ~/check_cw check_cw.cpp -lpthread
~/check_cw lattices/D33434.txt 33434 certs/D33434-milestone.cert 3
#    expect: ACCEPTED: M x <= lambda x holds for all 32111 states (67686 steps, 4230 refused); mu <= 21661127/10000000 = 2.1661127

# 3. A damaged copy must be rejected by both
python check_small.py --corrupt certs/D33434-milestone.cert bad.cert
python check_small.py bad.cert lattices/D33434.txt D33434
#    expect: REJECTED: 1 states violate the inequality
~/check_cw lattices/D33434.txt 33434 bad.cert 3

# 4. The best Cairo bound in the table above (75 MB, in WSL only; made again by run_list.sh with lists/tierA.txt)
cd ~/sawB; ./check_cw lattices/D33434.txt 33434 big/D33434-K30-H9-A4.cert 3
```

sha256: `certs/D33434-milestone.cert` e0d4eb0767bdddc710e02aa8ad4ab60c523d0406c7422e885d7f3607e49554c6,
`lattices/D33434.txt` ef337532ac6c8e65358b50bb0b652f8486d808f31562d5486a2a322a2903243a.

### The exact statement each check establishes

Notation. G is the lattice, S = (s_0, ..., s_m) a self-avoiding walk, X(S) > 0 the stored value, P/Q the stored fraction (21661127/10000000 for the milestone).
The certificate stores N walks, one for each orbit under the translations and symmetries of G; A is the set of all their images, and X is constant on orbits.
For a walk S in A and a neighbour v of s_m, the rules proved below either refuse the step (allowed only if no doubly extendable walk can make it) or give a
walk T(S,v) in A, obtained from S.v by dropping old vertices and by short cuts.

**`check_cw` prints ACCEPTED only if all of these hold:**

1. The table describes a connected, periodic, planar map (Euler number 0 on the quotient, every face closes up) in which every face has the degree sequence
   3,3,4,3,4 in cyclic order, up to reflection. That is the dual of the Archimedean tiling (3^2,4,3,4).
2. For each of the N stored walks S: Q * sum over v of X(T(S,v)) <= P * X(S), where v runs over the steps that are not refused. The stored 32-bit floats are read as
   exact integers after scaling, and the sums are done in 128-bit integers. T(S,v) is recomputed by the checker and must be stored; otherwise it rejects.
3. Every walk with the least stored number of steps, from a vertex of each class, that is not refused lies in A. So every long walk has a starting state.

**`check_small.py` prints ACCEPTED only if** 2 and 3 hold, computed again with exact fractions, other data structures and its own geometry, and instead of 1 the table
is isomorphic to an explicit description of the lattice written separately in that program.

**What follows, with the proof below.** Let e_n(v) be the number of n-step walks from v that extend to infinity at both ends. From 2 and 3, by induction on n,
e_n(v) <= C (P/Q)^n with a constant C that does not depend on n or v. By the theorem of Grimmett, Holroyd and Peres (statement (E)), e_n has the same growth rate mu
as the number c_n of all self-avoiding walks. Hence **mu <= P/Q**. For a certificate checked with `plain`, nothing is refused and no blocked vertex is used, so the same
induction gives c_n(v) <= C (P/Q)^n for all walks, and mu <= P/Q follows without (E).

**Step 3 of the commands** establishes only that the checkers can fail. **None of the checks** gives a lower bound, says how far P/Q is from mu, checks the written
proof, or shows that the bound was not known before.

## Check any other bound

All commands start in this folder. The small Cairo certificate of the table, as an example:

```
# Windows, slow independent checker, about 2 minutes: expect "ACCEPTED: mu <= 21661161/10000000 = 2.1661161"
python check_small.py certs/D33434-K18-H8-A4.cert lattices/D33434.txt D33434

# WSL, C++ checker (last number = threads)
g++ -O2 -march=native -std=c++17 -o ~/check_cw check_cw.cpp -lpthread
~/check_cw lattices/D33434.txt 33434 certs/D33434-K18-H8-A4.cert 3
```

A damaged copy must be rejected: `python check_small.py --corrupt certs/D33434-K18-H8-A4.cert bad.cert`, then either checker on `bad.cert`.

The large certificates (12 bytes a state) are not in this folder. They are in WSL under `~/sawB/big/`, and they can be made again:

```
gcc -O3 -march=native -o laves_saw laves_saw.c -lm -lpthread          # in a WSL folder with lattices/, lists/, run_list.sh
g++ -O2 -march=native -std=c++17 -o check_cw check_cw.cpp -lpthread
bash run_list.sh lists/tierA.txt 3 big                                # makes and checks; resumes from checkpoints; tierB.txt: larger runs
./check_cw lattices/D33434.txt 33434 big/NAME.cert 3                  # checks one of them again
```

The names of the tables and their face sequences are in `lists/*.txt`. The values depend on the last digits of a floating-point iteration, so a new run can
give a bound that differs by about 1e-6. The checkers do not depend on this. `check_small.py` on all of `certs/`: `python recheck_small.py 3`.

The complete output of every large run and its check is in `logs/NAME.log`, the output of the Python checker in `logs/recheck_python.txt`.

Files: `gen_lattices.py` (tables, duals of the Archimedean tilings), `laves_saw.c` (finds the vector), `check_cw.cpp` and `check_small.py` (checkers; no code shared with
`laves_saw.c` or with each other), `brute.c` (walk counts), `run_list.sh`, `recheck_small.py`.

**Certificate format.** One text line, `TABLE lambda P / Q states N ...`, ended by a newline. Then N records of 12 bytes, little-endian: the walk code (unsigned 64-bit) and
the value X (32-bit float), in increasing order of the code. Number all walks without immediate reversal by length, then by start class, then by their steps in lexicographic
order (step i = i-th neighbour in the table; the reversing step is left out). Start classes are only the least class of each orbit under the symmetries. The code of a walk is the least
number among its images under the symmetries that send its start class to that least class.

The numbering starts at 0 with the walks of no steps. **Table format:** the number of classes, then for each class its degree and, in cyclic order, the class and the cell shift (x, y) of each neighbour.

K is the largest size of a stored walk: its number of steps plus A/4 times the graph distance of its ends, rounded up. H is the age, in steps, from which a possible short cut must be made.

## Why the computation gives an upper bound

G is one of the lattices: an infinite, connected, planar periodic graph. Z^2 acts on it by translations with finitely many vertex
classes, so G is quasi-transitive but not vertex-transitive. c_n(v) is the number of n-step self-avoiding walks (SAWs) from v, and
c_n = max_v c_n(v), a maximum over finitely many classes.

**The connective constant.** Cutting an (m+n)-step SAW after m steps gives c_{m+n} <= c_m c_n, so mu = lim c_n^{1/n} exists (Fekete).
Every bound below holds for the maximum over all start classes, so also for each start vertex. That c_n(v)^{1/n} tends to the same mu
for every v is Hammersley's theorem for connected quasi-transitive graphs (1957). It is not needed for an upper bound.

**Extendable walks.** A SAW is doubly extendable if it is a piece of a two-way infinite SAW. Let e_n(v) count the doubly extendable
n-step SAWs from v. Grimmett, Holroyd and Peres (*Extendable self-avoiding walks*, arXiv:1307.7132v2, Theorem 1(i), statement and definitions
read on 2026-12-25) prove that lim (max_v e_n(v))^{1/n} exists and equals mu, for every infinite, locally finite, strongly connected, quasi-transitive directed graph.
An undirected graph is the case where every edge is directed both ways, so the theorem covers all lattices here. Hence:

> (E) If e_n(v) <= C L^n for all v and n, then mu <= L.

The bounds marked "plain" do not use (E). They bound c_n(v) itself.

**Valid states.** Let w = (w_t), t in Z, be a two-way infinite SAW. A SAW S = (s_0..s_m) in G is *valid at time t* if
(a) s_m = w_t; (b) no w_u with u > t lies on S; (c) there is an infinite SAW P that starts at s_0, meets S only in s_0, and contains no
w_u with u > t. At t = 0 the one-vertex walk (w_0) is valid: take P = w_0, w_-1, w_-2, ...

1. *Step.* If S is valid at t, then v = w_{t+1} is a neighbour of s_m, is not on S by (b), and W = (s_0..s_m, v) is valid at t+1 with
   the same P: P does not contain v by (c).
2. *Refusal.* If W = (s_0..s_m) is valid, then s_m and s_0 each have an infinite path that avoids the rest of W: the future
   w_t, w_{t+1}, ... by (b), and P by (c). So if a finite search shows that one of them has none, W is not valid, and the step to v is not
   made by any two-way infinite SAW.
3. *Forgetting old vertices.* If S is valid, so is each suffix (s_a..s_m): use the path s_a, s_{a-1}, ..., s_0 followed by P. It is
   self-avoiding, meets the suffix only in s_a, and avoids the future by (b) and (c).
4. *Blocked vertices.* Let W be valid at t. Let u be a vertex off W with at most one neighbour off W, and adjacent neither to s_m nor
   to s_0. Then u is not in the future and not on P. If u = w_r with r > t, then r >= t+2, because u is not adjacent to w_t. So w_{r-1}
   and w_{r+1} are two different neighbours of u in the future, hence off W, a contradiction. If u is on P, it is not its first vertex
   (s_0 is on W) nor its second (u is not adjacent to s_0), so its two neighbours on P are off W, the same contradiction.
5. *Short cuts.* Let W be valid and let S' be any SAW from s_0 to s_m whose vertices are vertices of W or vertices blocked by W in the
   sense of 4. Then S' is valid with the same P. The programs use S' made from W by one or two replacements of a piece
   s_i..s_j by the edge s_i s_j, or by s_i, u, s_j with u blocked. By 3, every suffix of S' is valid too.

**The automaton.** A finite set A of SAWs is stored, closed under translations and the symmetries of G (the file has one walk per orbit),
with numbers X(S) > 0 that are constant on orbits. For S in A and a neighbour v of its last vertex, off S, let W = S.v. If W is refused by
rule 2, there is no transition. Otherwise T(S,v) is an element of A that is W itself or a suffix of a walk S' of rule 5.
The programs take W if it is stored. Otherwise they take the longest stored suffix of W and of each S', and among these the one with the least X. The checker verifies for every S in A

> (I)  sum over v of X(T(S,v)) <= L X(S),

and that every SAW with m_0 steps that is not refused at any step belongs to A, where m_0 is the least number of steps of a walk in A.
Rules 2, 4 and 5 and the set A are invariant under the symmetries of G, so (I) for one walk of an orbit gives (I) for all of it.

**Conclusion.** Take a doubly extendable n-step SAW from v, n >= m_0, and a two-way infinite SAW w that extends it. Let S(m_0) be its first m_0 steps
and S(t+1) = T(S(t), w_{t+1}). By 1 to 5 every transition exists and every S(t) is valid. T does not depend on w, so different n-step
walks give different sequences of steps in the automaton. So e_n(v) is at most the number of (n-m_0)-step paths in the automaton that start
at the m_0-step walks from v. With M the transition matrix, (I) says M X <= L X entrywise, and M has non-negative entries, so
M^k X <= L^k X (the Collatz-Wielandt bound). The number of k-step paths from S is at most (M^k X)(S) / min X <= L^k X(S) / min X. Therefore
e_n(v) <= C L^n with C independent of n and v, and mu <= L by (E). QED

**Plain bounds.** If no step is refused and only short cuts along edges are used, then all vertices of all states were visited by the walk. Then
(a) and (b) alone carry the argument for every finite SAW, extendable or not, and c_n(v) <= C L^n directly.

**Where Alm-type hypotheses for non-transitive graphs enter:** the start class is part of the state (a state is a walk with its vertex classes),
one vector X covers all classes at once, and the constant C is a maximum over the classes. M need not be irreducible for this argument.

## Why the bridge counts give a lower bound

This part is Kesten's method for a graph with several vertex classes. It does not use statement (E).

Let h be a height on the vertices with h(v + t) = h(v) + l(t) for every translation t, l linear. (The files `lower/NAME.heights` hold integers A, B, H[0], H[1], ...
with h(class c, cell (x, y)) = A x + B y + H[c]. Any choice is allowed. The one used puts each vertex at the mean height of its neighbours.)
A **bridge** is a self-avoiding walk (s_0..s_n), n >= 1, with h(s_0) < h(s_i) <= h(s_n) for 0 < i <= n. An index 0 < j < n is a **cut** if h(s_i) <= h(s_j) for i <= j and
h(s_i) > h(s_j) for i > j. A bridge without a cut is **irreducible**. F_n(c, d) is the number of irreducible bridges with n steps from a fixed vertex of class c to
any vertex of class d, and F_N(x) is the matrix with entries sum_{n <= N} F_n(c, d) x^n.

1. *Joining.* If one bridge ends where a second one starts, the vertices of the second, after its start, lie strictly above all of the first. So the joined walk is
   self-avoiding, and it is a bridge.
2. *Uniqueness.* Join irreducible bridges. Each joint is a cut. A cut inside one of the pieces would be a cut of that piece, which has none. So the cuts are exactly the
   joints, and different chains of irreducible bridges give different bridges.
3. *Growth.* So the number of self-avoiding walks from class c with n steps is at least the coefficient of x^n in the sum over k of (F_N(x)^k 1)(c).
   Suppose F_N(x) y >= y entrywise for some x > 0 and some vector y >= 0, y != 0. All entries of F_N(x) are non-negative, so F_N(x)^k y >= y for every k.
   Take c with y_c > 0. Then sum_k (F_N(x)^k 1)(c) >= sum_k y_c / max(y) is infinite. So sum_n c_n(c) x^n diverges, limsup c_n(c)^{1/n} >= 1/x, and **mu >= 1/x**. QED

**What the programs establish.** `bridges.c` (forward search) and `bridges_rev.cpp` (search from the last vertex downwards; no shared code) each count F_n(c, d) for n <= N.
`lower_bound.py bound N FILE1 FILE2` stops unless both files are equal, and then verifies F_N(x) y >= y in integers, with x = 10^7/P. It prints mu >= P/10^7.
That the table is the named lattice is checked by the two checkers of the upper bounds.

```
gcc -O3 -march=native -o bridges bridges.c -lpthread                       # WSL
g++ -O3 -march=native -std=c++17 -o bridges_rev bridges_rev.cpp -lpthread
python3 lower_bound.py bound 25 lower/D3464-N25.fwd lower/D3464-N25.rev    # seconds: the inequality from the stored counts
rm -f a b; ./bridges lattices/D3464.txt lower/D3464.heights 25 3 a; ./bridges_rev lattices/D3464.txt lower/D3464.heights 25 3 b      # minutes: the counts again
python3 lower_bound.py bound 25 a b
SRC=. bash run_lower.sh lists/lower.txt                                    # everything; resumes after a stop
```

**Tests.** For all eight lattices the counts of all bridges agree between both programs, and the irreducible counts agree with F = 1 - 1/B computed from them (n up to 9 to 22).
Direct listing in Python (`lower_bound.py brute`) agrees for Cairo and the square lattice (n <= 7), the honeycomb (n <= 11), and for the count files of D(3,4,6,4) and D(3^3,4^2) (n <= 8). A count file with one count raised by 1 is refused. Honeycomb, N = 26: mu >= 1.8054887, below the
exact 1.8477591, as it must be. Square, N = 18: mu >= 2.5538997, below the published lower bound 2.62006.


## What is not proved

- `check_cw` ignores up to 11 stray bytes at the end of a certificate. `check_small.py` makes its checks with `assert`, so it must not be run with `python -O`.
- Where the table of lower bounds says no, the published lower bound stands.
- The lower bounds rest on two enumeration programs that agree, and on the exact inequality. Neither program was verified formally.
- The bounds of the first table rest on a theorem of Grimmett, Holroyd and Peres that I cite and did not reprove. I read its statement and definitions, not its proof. The plain bounds do not use it.
- The published values were read in a thesis table, not in Alm's paper.
- `check_cw` was not itself verified formally. Its rules agree with the Python checker on the certificates in `certs/`, but the largest certificates were seen by `check_cw` only.
- That each table is the named Laves lattice rests on the degree sequence round every face (C++) and on an isomorphism with a second construction (Python).
- Priority is not established. The searches of 2026-12-25, 17:03 (Zenodo, arXiv, Hexagon, OEIS, and the GitHub registries physics-commons, open-math-agents and V3R1T4S)
  found no bound for a Laves lattice newer than 2005. A failed search is not an absence.
- Related work, taken from `../PRIOR-ART-2.md`, section B (its author read the record pages, not the PDFs): J. Hernandez, Zenodo 24986341 (8 December 2026), certified two-sided bounds for
  Z^d, the triangular and several Archimedean lattices, and Zenodo 24625408 (28 November 2026), lower bounds for eight Archimedean lattices. By their record pages neither treats a Laves
  lattice. The Laves lattices are the duals of the Archimedean ones, so the step from there to here is small.
- The method is not mine: walks with finite memory (Pönitz and Tittmann), short cuts and refusal of trapped walks (Couronné, square lattice), and bridges (Kesten).

## Validation

| Test | Result |
|---|---|
| Plain memory K on the square lattice (short cuts and refusal off) | K = 4, 6, 16, 22: 2.8312, 2.7756, 2.6939, 2.6791987. The published values are 2.8312 (K = 4) and 2.679192495 (K = 22, Pönitz and Tittmann, read in arXiv:2211.16146). Mine is larger by the safety margin of 6e-6 |
| Honeycomb, exact value sqrt(2+sqrt(2)) = 1.8477591 | Upper bounds 1.8748 (K = 20), 1.8712215 (K = 24): above it, as they must be. The lower side is in the section on bridges: 1.8054887 |
| Walk counts, `brute.c` | Kisrhombille, degree 12, 6 and 4 classes: equal to OEIS A326743, A326744, A326745 for n = 1 to 9 |
| Lattice tables | `check_small.py` builds all eight lattices from a different description and finds an isomorphism with each table. `check_cw.cpp` checks that every face closes up and has the degree sequence of its name |
| Every extendable walk is accepted | Cairo, K = 10: all 333,248 walks of 13 steps followed. 322,448 are doubly extendable, none was refused (`check_small.py --accept`) |
| Damaged certificate | One value lowered by 0.1%: rejected, 1 state violates the inequality |

## Log (Toronto time, 2026-12-25)

- 03:46 Prediction written, before any program existed.
- 03:55 `laves_saw.c`, plain memory K. 04:00 read arXiv:2211.16146 (Couronné 2022): when a state is too long, replace a piece of it by a short cut
  instead of dropping the oldest vertices, and refuse trapped walks. I use this idea with my own rules, stated and proved above.
- **Error 1 (04:02 to 04:06), bounds void.** The Cairo bound fell to 2.1359 at K = 22, too close to the estimate 2.132. Brute-force counts to n = 26
  put mu near 2.131, so a larger K would have crossed it. Cause: one blocked vertex used twice in a walk gave an invalid code that
  matched another state.
- **Error 2 (found 04:14, fixed 04:20), bounds void.** The independent checker rejected the certificates (302 of 32,111 states for Cairo, K = 18, and five
  other lattices). Cause: the newest vertex itself could be taken as a blocked vertex. The checker also found stored values rounded the
  wrong way at the level 1e-7.
- **Every bound computed before 04:20 is void** (an earlier version of this file said 04:30). None is quoted here except in these two items.
- 04:21 First milestone: D(3^2,4,3,4) <= 2.1661127, accepted by both checkers.
- 04:27 The matrix is now stored and iterated apart from the choice of short cuts; several times faster.
- 04:35 to 17:00 and 17:25 to 17:39 session down; the running jobs were lost. `laves_saw` now writes a checkpoint after every outer step.
- 17:06 The checker now also recomputes the code of every stored walk.
- 17:18 All eight upper bounds are below Alm's, also with the plain rules.
- 17:22 A cheap first pass switched the short cuts off in the wrong place and made one run explode in size. Fixed; no bound was affected.
- 17:51 to 18:12 third stop, WSL restarted. All files in `~/sawB` survived; no job had partial output that was lost.
- 17:50 The run D(3^4,6), K = 26 stopped at once with the message `dist`: a guard on graph distances over the search window (190) was too small for this lattice.
- 18:14 Guard fixed (distances beyond 100 are never used). `check_cw` now also refuses input whose walk codes could overflow 64 bits or whose walks could leave its board.
- 18:15 to 18:42 fourth stop. The run D(3^4,6), K = 26 resumed from its checkpoint. From here each accepted bound is copied to `logs/` and into this file at once.
- 18:47 The large certificates made before 17:39 were checked again with the final `check_cw`; the damaged copy of the milestone certificate is rejected by both checkers.
- 18:50 Lower bounds started: bridges, first all of them, then (18:56) only the irreducible ones, 15 to 30 times faster. A random search for better heights (15 to 70 tries per lattice, short bridges) found nothing better than the harmonic ones.
- 19:16 The run D(3,12^2), K = 16 was refused by a size limit of the program (`rank space too large`). Limit lifted; run started again.
- 19:37 I stopped that run after 2 of 4 passes, because each pass took over 10 minutes and the threads were needed for the lower bounds. No bound came out of it. Its checkpoint is in `~/sawB/big`.
- 19:39 to 20:15 computer restarted. Lower-bound counts for D(3,12^2) (N = 16, forward half done) and Cairo (N = 35, 1 of 6 classes) were cut off. 20:17 resumed with one thread.
  D(3^4,6), dice and D(4,8^2) were not started; by extrapolation they need N of about 36, 30 and 20.
- 20:21 D(3,12^2) >= 5.3839201 finished. 20:32 Points 2, 3, 5 and 6 of `REFEREE.md` corrected in this text; no number changed.
- 21:07 D(4,6,12) >= 4.4717456 (N = 18) finished; it replaces 4.4423704 (N = 15). Both counting programs agree; the referee's program has not recounted it.
- Tried and dropped: a larger look-ahead with a small stored set (K > k0; costs more time than it gains); a filter that skips
  hopeless candidates (10 to 20% faster, bounds worse by 2e-4 to 2e-3); other weights of distance against length (no difference beyond 2e-4).

## Prediction (written before any program existed, 2026-12-25)

Method: walks with no closed loop of length at most K (memory K), counted by a finite automaton, bound from a positive
vector x with M x <= lambda x. Limits: 4 threads, 4 GB, runs of minutes.

| Lattice | Alm upper | Estimate | K I expect to reach | Upper bound I expect | Chance to beat Alm |
|---|---|---|---|---|---|
| D(3^2,4,3,4) Cairo | 2.16832 | 2.132 | 30 | 2.150 | 95% |
| D(3^3,4^2) prismatic | 2.18672 | 2.152 | 30 | 2.170 | 95% |
| D(3^4,6) floret | 2.23507 | 2.193 | 29 | 2.213 | 95% |
| D(3,4,6,4) deltoidal | 2.82818 | 2.763 | 22 | 2.795 | 95% |
| D(3,6,3,6) dice | 2.81774 | 2.761 | 22 | 2.795 | 90% |
| D(4,8^2) tetrakis | 4.56537 | 4.442 | 14 | 4.53 | 85% |
| D(4,6,12) kisrhombille | 4.78723 | 4.624 | 14 | 4.73 | 85% |
| D(3,12^2) triakis | 5.79621 | 5.595 | 13 | 5.74 | 85% |

All eight improved: 70%. Most likely failure: K too small on the three high-mu lattices.
Lower bounds: I give 30% to improving any of them.

## The referee's open points (REFEREE.md, 2026-12-25)

- **The published values are second-hand.** They come from Table 4.1 of Parviainen's thesis, not from Alm's paper. Read Alm (2005) before any use.
- Where the text says "the least X", the checkers take W if it is stored, else the longest stored suffix of each candidate. Harmless for the bounds.
- `check_cw` ignores up to 11 stray bytes at the end of a file, and the safety checks of `check_small.py` are asserts, so never run it with `python -O`.
- States are numbered from 0 and walks may have zero steps; the layout of the lattice tables is described only in `gen_lattices.py`.
- Lower bounds: the referee recounted D(3,4,6,4) and D(3^3,4^2); the main session recounted Cairo (N = 35) and D(3,12^2) (N = 16) with the referee's program
  `referee/irb.cpp` and `referee/irbchk.py`. All counts are equal and the exact inequality holds.
