VERDICT: partial

RESULT:
I did not decide the problem. I proved that the inequality holds with an EXPONENTIAL f, namely
f(C) = 2^{C/4}/(4C), for a large class of graphs. The class contains every connected G whose maximum degree
is at most 2^{C/4}, every G with a Hamilton path (any degrees), and more generally every G that is
"forest-tough" in the sense of Theorem 4 below. I also give three companion results (Theorems 2, 5 and 6) that
cover other regimes. Notation: n = |V(G)|, e = e(G), d = e/n, "H -> G" means H is Ramsey for G, and log = log_2.

Theorem 4 (main). Let C >= 16 and let G have e >= Cn edges. Suppose G has a spanning forest F with q trees such that
      beta(F) := q + sum_{v : deg_F(v) > 2^{d/4}} deg_F(v)  <=  e / (4 log n + 2d + 8).
Then R̂(G) >= 2^{d/4} e/(4d) >= (2^{C/4}/(4C)) e.
  The condition holds in particular if
  (a) G is connected and Δ(G) <= 2^{C/4} (take any spanning tree: beta = 1);
  (b) G has a Hamilton path, whatever its degrees (beta = 1);
  (c) G is connected and its vertices of degree > 2^{d/4} have total degree <= e/(4 log n+2d+8) - 1;
  (d) Δ(G) <= 2^{C/4} and G has at most e/(4 log n + 2d + 8) connected components.
The general inequality behind it (Theorem 3') is R̂(G) >= min{ n 2^{e/(2n)}/(4k), 2^{(e-4)/(4 beta)-1} }, where
beta = q + sum of deg_F(v) over the forest vertices with deg_F(v) > k. It holds for every graph with e >= 4n,
every spanning forest F and every k >= 1.

Theorem 2 (dense regime). If δ(G) = δ then R̂(G) >= (δ - 1/2) R(G). Consequently, if e >= Cn (C >= 2) then
R̂(G) >= (C-1) 2^{C/2-2}. In particular, if n <= 2^{C/8} then R̂(G) >= (C-1) 2^{C/4-1} e.

Theorem 5 (many copies of a small dense graph). Let F be connected with k >= 2 vertices and rho = e(F)/(k-1).
Let τ_F(G) be the least number of vertices of G that meet every copy of F. Then R̂(G) >= 2^{rho-3} τ_F(G).
For example, if G is the disjoint union of t copies of a connected F with e(F) >= C|F| and |F| <= 2^{C/2}, then
R̂(G) >= (2^{C/2-3}/C) e(G).

Theorem 6 (a star-like case). If t >= s^2 + s log s + 2, then R̂(K_{s,t}) > s t 2^s/(2e_0) = (2^s/(2e_0)) e(K_{s,t}),
where e_0 = 2.718... is Euler's number.

Comparison with what is known: the brief lists only R̂ >= e and Chvátal's formula. Nothing I proved goes past
the classes above. The two cases left open are (i) graphs with very many small components of many different
isomorphism types, and (ii) graphs in which, for every spanning forest, much of the degree mass sits on vertices
of degree > 2^{d/4} (star-like or hub structure; K_{s,t} is handled separately by Theorem 6). For these I do not
prove even f(C) = C·ω(1).

KEY IDEA:
Colour H at random. The expected number of monochromatic copies of G is emb(G,H)·2^{1-e}, so it is enough to
show emb(G,H) < 2^{e-1}. A random-walk argument gives emb(G,H) <= N^q · max_φ prod_{u not a root}
deg_H(φ(parent(u))), with the parents taken along a spanning forest of G. Fix a threshold D = 2^{e/(2n)}. The
vertices of H of degree < D contribute at most D^n = 2^{e/2} in total. Because φ is injective, the vertices of H
of degree >= D ("hubs") that φ uses are distinct. Their degrees sum to at most 2m and there are at most 2m/D of
them, so by AM-GM their contribution is at most D^{2km/D}, where k is the forest's maximum degree. This term is
negligible once m <= n D/(4k). So a graph with fewer edges than about n 2^{e/(2n)}/k cannot be Ramsey for G. The
hub/non-hub split also gives Theorem 5, by the deletion method instead of the first moment. Theorem 2 comes from
peeling: a colouring of the low-degree part of H can be chosen so that no monochromatic graph of minimum degree δ
can use it.

PROOF:
Conventions. emb(G,H) is the number of injective homomorphisms V(G) -> V(H). Deleting isolated vertices of H
changes neither e(H) nor whether H -> G, so I always assume H has none. Then N := |V(H)| <= 2m, where m = e(H).
If H -> G then K_{|V(H)|} -> G, so |V(H)| >= R(G). Under a uniformly random red/blue colouring, a fixed embedding
of G is monochromatic with probability 2^{1-e(G)}, because its e(G) image edges are distinct. So if
emb(G,H) 2^{1-e(G)} < 1, then some colouring of H has no monochromatic copy of G, i.e. H is not Ramsey for G.

Lemma 1. If G has n >= 2 vertices and e >= 1 edges, then R(G) > 2^{(e-1)/n}.
Proof. Put N = floor(2^{(e-1)/n}). If N < n, then R(G) >= n > N. Otherwise colour K_N at random. The expected number
of monochromatic copies of G is at most (N)_n 2^{1-e} < N^n 2^{1-e} <= 1, so some colouring has none and R(G) > N.
Since N + 1 > 2^{(e-1)/n}, the claim follows. ∎

Theorem 2. (i) If δ(G) = δ >= 1, then R̂(G) >= (δ - 1/2) R(G). (ii) If e(G) >= Cn with C >= 2, then
R̂(G) >= (C-1)2^{C/2-2}. If moreover n <= 2^{C/8}, then R̂(G) >= (C-1)2^{C/4-1} e(G).
Proof. (i) Let H -> G. Delete vertices of degree <= 2δ-2 one at a time. Call them v_1, ..., v_r in deletion
order, and let H° be what remains, so δ(H°) >= 2δ-1 if H° is nonempty. Vertex v_i has at most 2δ-2 "forward"
edges, i.e. edges to {v_{i+1}, ..., v_r} ∪ V(H°). Every edge of H outside H° is a forward edge of exactly one v_i.
Take any colouring χ° of H°. Extend it by colouring the forward edges of each v_i so that at most δ-1 are red and
at most δ-1 are blue. Since H -> G, the extended colouring has a monochromatic copy G* of G. Suppose G* contains
some v_i, and take the least such i. Every G*-neighbour of v_i is then a forward neighbour, so v_i has at most
δ-1 neighbours in G* in the colour of G*. This contradicts δ(G*) = δ. So G* ⊆ H°, and G* is monochromatic under
χ°. As χ° was arbitrary, H° -> G. Hence |V(H°)| >= R(G) and e(H) >= e(H°) >= (2δ-1)|V(H°)|/2 >= (δ-1/2) R(G).
(ii) Delete from G, one at a time, vertices whose current degree is < C/2. Each deletion removes < C/2 edges, so
fewer than Cn/2 <= e/2 edges are removed in total. The remaining graph G' therefore has e' > e/2 edges, n' <= n
vertices and δ(G') >= C/2 (so n' >= 2 and e' >= 1). From e' - 1 > Cn/2 - 1 >= Cn'/2 - 1 we get
(e'-1)/n' > C/2 - 1. By (i) and Lemma 1, R̂(G) >= R̂(G') >= ((C-1)/2) R(G') >= ((C-1)/2) 2^{C/2-1}.
If n <= 2^{C/8}, then e <= n^2/2 <= 2^{C/4}/2, and dividing gives the last claim. ∎

Lemma 3 (counting). Let G have n vertices, let F be a spanning forest of G with q trees, let k >= 1 be real, and
put σ = sum of deg_F(v) over the vertices v with deg_F(v) > k. Let H have m edges and no isolated vertices. Then
for every real D >= 3,
      emb(G,H) <= N^q (2m)^σ D^{n - q + 2km/D}.
Proof. Root each tree of F. Write p(u) for the parent of a non-root u and ch(v) <= deg_F(v) for the number of
children of v. Consider this random process: the images of the q roots are independent and uniform on V(H); then,
in breadth-first order, each non-root u gets φ(u) uniform in N_H(φ(p(u))), which is nonempty. Every embedding φ of
G into H is a possible outcome, with probability N^{-q} prod_{u non-root} deg_H(φ(p(u)))^{-1}, and distinct
embeddings are distinct outcomes. These probabilities sum to at most 1, so
emb(G,H) <= max_φ N^q W(φ), where W(φ) = prod_{v in V(G)} deg_H(φ(v))^{ch(v)}.
Fix an embedding φ and let B = {x : deg_H(x) >= D}. Then |B| <= 2m/D. Split V(G) into three sets:
  V1 = {v : φ(v) ∉ B}. Each factor is <= D^{ch(v)}, so the product over V1 is <= D^{Σ_v ch(v)} = D^{n-q}.
  V2 = {v : φ(v) ∈ B, ch(v) <= k}. Each factor is <= deg_H(φ(v))^k. The images φ(v), v ∈ V2, are j <= |B| <= 2m/D
       DISTINCT vertices (φ is injective), and their degrees sum to <= 2m. By AM-GM their product is
       <= (2m/j)^j. The function x ln(2m/x) is increasing on (0, 2m/e_0], and 2m/D <= 2m/e_0 because D >= 3, so
       (2m/j)^j <= D^{2m/D}. Hence the product over V2 is <= D^{2km/D}.
  V3 = {v : φ(v) ∈ B, ch(v) > k}. Each factor is <= (2m)^{ch(v)} <= (2m)^{deg_F(v)}, since degrees are < N <= 2m.
       The product over V3 is <= (2m)^σ.
Multiplying the three bounds gives W(φ) <= (2m)^σ D^{n-q+2km/D}, and the lemma follows. ∎

Theorem 3'. Let e(G) = e >= 4n, let F be a spanning forest of G with q trees, let k >= 1, and put β = q + σ with σ
as in Lemma 3. Then R̂(G) >= min{A1, A2}, where A1 = n 2^{e/(2n)}/(4k) and A2 = 2^{(e-4)/(4β) - 1}.
Proof. Let H -> G have m edges and no isolated vertices, and suppose m <= A1 and m < A2. Take D = 2^{e/(2n)}, so
D >= 4. By Lemma 3, with N <= 2m,
log(emb(G,H) 2^{1-e}) <= 1 - e + β log(2m) + (e/(2n))(n - q + 2km/D) <= 1 - e + β log(2m) + e/2 + kme/(nD).
From m <= A1 = nD/(4k) we get kme/(nD) <= e/4. From m < A2 we get β log(2m) < e/4 - 1. The total is therefore
< 0, so the expected number of monochromatic copies is < 1 and H is not Ramsey for G, a contradiction. Hence every
Ramsey H has m > A1 or m >= A2, that is, m >= min{A1, A2}. ∎

Proof of Theorem 4. Let d = e/n >= C >= 16 and X = 4 log n + 2d + 8. Since d <= (n-1)/2 we have n >= 33, and then
e = dn >= X (16(n-2) >= 4 log n + 8). Apply Theorem 3' with k = 2^{d/4}. Its σ is exactly the sum in the
definition of beta(F), so β = beta(F) <= e/X. Then A1 = n 2^{d/4}/4 = 2^{d/4} e/(4d). Also
(e-4)/(4β) >= (e-4)X/(4e) = X/4 - X/e >= X/4 - 1, so log A2 >= X/4 - 2 = log n + d/2, which gives
A2 >= n 2^{d/2} >= A1. Therefore R̂(G) >= A1 = 2^{d/4} e/(4d). Finally, x -> 2^{x/4}/x is increasing for
x >= 4/ln 2, and d >= C >= 16, so 2^{d/4}/(4d) >= 2^{C/4}/(4C).
The special cases: (a) take a spanning tree T. Then deg_T <= Δ <= 2^{C/4} <= 2^{d/4}, so the sum is empty and
beta = 1 <= e/X. (b) A Hamilton path has degrees <= 2 <= 2^{d/4}, so beta = 1. (c) For any spanning tree T,
deg_T <= deg_G, so beta(T) <= 1 + sum_{deg_G(v) > 2^{d/4}} deg_G(v) <= e/X. (d) Take one spanning tree per
component. All degrees are <= 2^{d/4}, so beta = number of components <= e/X. ∎

Theorem 5. Let F be connected with k >= 2 vertices and rho = e(F)/(k-1). Then R̂(G) >= 2^{rho-3} τ_F(G).
Proof. Let H -> G with m edges and no isolated vertices. Let D = 2^{rho-1}, B = {deg_H >= D} and L = V(H) \ B, so
|B| <= 2m/D = 2^{2-rho} m. Count embeddings of F into H[L] along a rooted spanning tree of F: the root has <= 2m
choices and every later vertex has < D choices. So there are at most 2m D^{k-1} such embeddings. Under a random
colouring the expected number of monochromatic ones is at most 2m D^{k-1} 2^{1-rho(k-1)} = 4m 2^{-(k-1)}. Fix a
colouring achieving at most this, and let X contain one vertex of each monochromatic embedding of F in H[L]. Then
|X| <= 2^{3-k} m. Every monochromatic copy of F in H meets B ∪ X: either it meets B, or it lies in H[L] and so
meets X. Let G* be a monochromatic copy of G. Each copy of F inside G* is monochromatic, so (B ∪ X) ∩ V(G*)
meets every copy of F in G* ≅ G. Hence τ_F(G) <= |B| + |X| <= m (2^{2-rho} + 2^{3-k}) <= 2^{3-rho} m, using
rho <= k/2 <= k-1. ∎
For G = tF with e(F) >= C|F| and |F| = k <= 2^{C/2}: rho > C, τ_F(G) = t and e(G) = t rho (k-1), so
R̂(G)/e(G) >= 2^{rho-3}/(rho k) >= 2^{rho/2-3}/rho >= 2^{C/2-3}/C.
Remark (several types, by the same proof). Suppose G contains t vertex-disjoint connected subgraphs, each
isomorphic to one of s graphs F_1, ..., F_s, each with >= k vertices and e(F_i) >= rho(|F_i| - 1). Take
D = 2^{rho} λ with λ = (2^{rho+1} s)^{-1/k}. The same argument then gives
R̂(G) >= (t/4) 2^{rho(1-1/k) - (1 + log s)/k}.

Theorem 6. If t >= s^2 + s log s + 2, then R̂(K_{s,t}) > s t 2^s/(2e_0).
Proof. Let H have m <= s t 2^s/(2e_0) edges, and colour it at random. In a monochromatic K_{s,t}, the s-side
vertices map into V_hi = {deg_H >= t}, and |V_hi| <= 2m/t <= s 2^s/e_0. Fix an s-set S ⊆ V_hi and a colour c.
The number of common neighbours w of S whose s edges to S all have colour c is Bin(|N(S)|, 2^{-s}): the edge
sets {wS} are disjoint, so these events are independent. Also |N(S)| <= m/s. So
P(this number is >= t) <= (e_0 (m/s) 2^{-s}/t)^t <= 2^{-t}. A union bound over all S and c gives probability
<= 2 (s 2^s/e_0)^s 2^{-t} < 1, because t > 1 + s^2 + s log(s/e_0). So some colouring has no monochromatic K_{s,t}. ∎

Sanity check. check_count.py (in this folder) compares brute-force embedding counts with the bound of Lemma 3 on
random small hosts with hubs. The largest ratio found was about 3e-4, well below 1.

STILL MISSING:
Every step above is proved; there are no GAPs inside the stated theorems. What is missing is the general case.
Theorem 3' already handles every G for which some spanning forest has small beta. So a full solution has to deal
with graphs in which every spanning forest has beta > e/(4 log n + 2d + 8). Such graphs have one of two features:
 1. Very many components (more than about e/log n), most of them small and dense, possibly all of different
    isomorphism types. The first-moment argument loses a factor N <= 2m for each component, because a component can
    sit anywhere in H. The deletion argument (Theorem 5 and its remark) instead loses a factor equal to the number
    s of distinct types. A union bound over all dense types on k vertices fails because there are 2^{Θ(k^2)} of
    them, compared with a gain of only 2^{O(rho k)}. Here random colourings probably fail: if H is huge, a random
    colouring of H contains monochromatic copies of every fixed small dense type. So a structured colouring, or an
    argument that R̂(⊔ T_i) is at least about sum_i R̂(T_i), seems necessary.
 2. Hubs: for every spanning forest, much of the degree mass lies on vertices of degree > 2^{d/4}. For connected
    G this forces G to have no spanning tree of maximum degree <= k := 2^{d/4}. By Win's theorem (1989: if
    c(G-S) <= (k-2)|S| + 2 for all S, then G has a spanning tree of maximum degree <= k), there is then a set S
    with c(G-S) > (k-2)|S| + 2. Theorem 6 settles the model
    case K_{s,t}, by a union bound over the images of the hub side combined with a Chernoff bound for the leaves.
    Extending that to general hub structures is open.
Already a superlinear-in-C bound (f(C)/C -> ∞, as Erdős asks) for these two families would finish the problem.
I found no counterexample: every construction I tried (disjoint unions, blow-ups, K_{s,t}, unions of cliques)
has R̂(G)/e at least exponential in C.
