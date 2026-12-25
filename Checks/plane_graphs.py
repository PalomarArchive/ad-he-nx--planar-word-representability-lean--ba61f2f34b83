"""Enumerate small simple biconnected plane graphs up to abstract isomorphism."""
from functools import lru_cache
from itertools import combinations


def boundary(face):
    return zip(face, face[1:] + face[:1])


def darts(faces):
    return {(u, v): i for i, face in enumerate(faces) for u, v in boundary(face)}


def adjacency(n, faces):
    rows = [0] * n
    for face in faces:
        for u, v in boundary(face):
            rows[u] |= 1 << v
    return tuple(rows)


@lru_cache(maxsize=100000)
def canonical(rows):
    """Equitable refinement and exhaustive individualization; exact isomorphism key."""
    def solve(cells):
        while True:
            blocks = [sum(1 << u for u in group) for group in cells]
            finer = []
            for group in cells:
                parts = {}
                for v in group:
                    signature = tuple((rows[v] & block).bit_count() for block in blocks)
                    parts.setdefault(signature, []).append(v)
                finer.extend(parts[k] for k in sorted(parts))
            if len(finer) == len(cells):
                break
            cells = finer
        if len(cells) == len(rows):
            order = [group[0] for group in cells]
            bits = 0
            for j, v in enumerate(order):
                for u in order[:j]:
                    bits = (bits << 1) | ((rows[v] >> u) & 1)
            return bits
        j = min((j for j, g in enumerate(cells) if len(g) > 1), key=lambda j:len(cells[j]))
        group = cells[j]
        return min(solve(cells[:j] + [[v], [u for u in group if u != v]] + cells[j+1:])
                   for v in group)
    return solve([list(range(len(rows)))])


def triangulations(n):
    faces = [(0, 1, 2), (0, 2, 1)]
    for v in range(3, n):
        a, b, c = faces.pop()
        faces.extend([(a, b, v), (b, c, v), (c, a, v)])
    queue = [tuple(faces)]
    seen = {canonical(adjacency(n, faces))}
    for faces in queue:
        inc = darts(faces)
        for (u, v), i in inc.items():
            if u > v:
                continue
            j = inc[v, u]
            a, = set(faces[i]) - {u, v}
            b, = set(faces[j]) - {u, v}
            if a == b or (a, b) in inc:
                continue
            new = list(faces)
            new[i], new[j] = (a, u, b), (b, v, a)
            key = canonical(adjacency(n, new))
            if key not in seen:
                seen.add(key)
                queue.append(tuple(new))
    return queue


def after_edge(face, u):
    start = (face.index(u) + 1) % len(face)
    return face[start:] + face[:start]


def census(n):
    queue = triangulations(n)
    seen = {canonical(adjacency(n, faces)) for faces in queue}
    for faces in queue:
        yield faces
        inc = darts(faces)
        for (u, v), i in inc.items():
            if u > v:
                continue
            j = inc[v, u]
            if len(set(faces[i]).intersection(faces[j])) != 2:
                continue
            # Delete uv and merge the oriented boundaries into a simple face.
            part = after_edge(faces[i], u)[:-1] + after_edge(faces[j], v)[:-1]
            new = [face for k, face in enumerate(faces) if k not in (i, j)] + [part]
            key = canonical(adjacency(n, new))
            if key not in seen:
                seen.add(key)
                queue.append(tuple(new))


def triangles(rows):
    return [t for t in combinations(range(len(rows)), 3)
            if all(rows[u] >> v & 1 for u, v in combinations(t, 2))]
