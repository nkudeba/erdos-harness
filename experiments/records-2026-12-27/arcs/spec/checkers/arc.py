"""Frozen checker: an (n, r)-arc in the projective plane over the field with q elements, q prime: n distinct points, at most r on a line.
The artifact is a list of [x, y, z] with 0 <= x, y, z < q, not all zero. Multiples of one vector are one point and count as a repetition."""


def check(doc, params):
    q, r = params["q"], params["r"]
    if not isinstance(doc, list) or not all(isinstance(p, list) and len(p) == 3 and all(type(x) is int and 0 <= x < q for x in p) and any(p) for p in doc):
        return False, f"expected a list of [x, y, z], integers from 0 to {q - 1}, not all zero"
    points = set()
    for p in doc:
        scale = pow(next(x for x in p if x), -1, q)
        points.add(tuple(x * scale % q for x in p))
    if len(points) != len(doc):
        return False, "a point is listed twice, perhaps as a multiple"
    if len(points) < params["n"]:
        return False, f"{len(points)} points; at least {params['n']} are needed"
    lines = [(1, b, c) for b in range(q) for c in range(q)] + [(0, 1, c) for c in range(q)] + [(0, 0, 1)]
    for a, b, c in lines:
        on = sum((a * x + b * y + c * z) % q == 0 for x, y, z in points)
        if on > r:
            return False, f"{on} points on the line {a}x + {b}y + {c}z = 0; at most {r} are allowed"
    return True, f"{len(points)} points, at most {r} on each of the {len(lines)} lines", len(points)
