"""Frozen checker: a graph on at least `n` vertices with no clique of size `clique` and no independent set of size `independent`.
The artifact is {"n": vertices, "edges": [[a, b], ...]} with 0 <= a < b < n and no edge twice."""
from itertools import combinations


def check(doc, params):
    if not isinstance(doc, dict) or set(doc) != {"n", "edges"} or type(doc["n"]) is not int or not isinstance(doc["edges"], list):
        return False, "expected {n, edges}"
    n, edges = doc["n"], doc["edges"]
    if n < params["n"] or n > 60:
        return False, f"{n} vertices; between {params['n']} and 60 are needed"
    for e in edges:
        if not (isinstance(e, list) and len(e) == 2 and all(type(x) is int for x in e) and 0 <= e[0] < e[1] < n):
            return False, f"{str(e)[:60]} is not an edge [a, b] with 0 <= a < b < {n}"
    adj = {tuple(e) for e in edges}
    if len(adj) != len(edges):
        return False, "an edge is listed twice"
    for size, want, name in ((params["clique"], True, "adjacent"), (params["independent"], False, "non-adjacent")):
        for s in combinations(range(n), size):
            if all((p in adj) is want for p in combinations(s, 2)):
                return False, f"the vertices {s} are mutually {name}"
    return True, f"a graph on {n} vertices with {len(edges)} edges, no {params['clique']}-clique and no independent set of size {params['independent']}", n
