"""Exact tests on an oriented sphere embedding. Sign bit 1 means increasing label order."""
from itertools import chain, combinations, permutations, product
from plane_graphs import boundary, darts, adjacency, triangles


def positive(triple):
    u, v, w = triple
    return (u < v < w) or (v < w < u) or (w < u < v)


def local_choices(rows, triples):
    """Propagate diamond equalities, then filter the remaining bits on four-cliques."""
    index = {t:i for i, t in enumerate(triples)}
    links = [[] for _ in triples]
    for u,v in combinations(range(len(rows)),2):
        if not rows[u] >> v & 1:
            continue
        common = [x for x in range(len(rows)) if (rows[u] & rows[v]) >> x & 1]
        for x,y in combinations(common,2):
            if rows[x] >> y & 1:
                continue
            i = index[tuple(sorted((u,v,x)))]
            j = index[tuple(sorted((u,v,y)))]
            diff = positive((u,v,x)) != positive((u,v,y))
            links[i].append((j,diff))
            links[j].append((i,diff))
    parts = []
    phases = {}
    for root in range(len(triples)):
        if root in phases:
            continue
        queue = [root]
        phases[root] = 0
        for i in queue:
            for j,diff in links[i]:
                needed = phases[i] ^ diff
                if j in phases and needed != phases[j]:
                    return
                if j not in phases:
                    phases[j] = needed
                    queue.append(j)
        parts.append(sum(1 << j for j in queue))
    rules = []
    for q in combinations(range(len(rows)),4):
        ts = list(combinations(q,3))
        if not all(t in index for t in ts):
            continue
        mask = sum(1 << index[t] for t in ts)
        patterns = set()
        for tail in permutations(q[1:]):
            order = (q[0],) + tail
            patterns.add(sum(1 << index[t] for t in ts
                             if positive(tuple(order.index(u) for u in t))))
        rules.append((mask,patterns))
    base = sum(1 << i for i,v in phases.items() if v)
    for choices in product((0,1), repeat=len(parts)):
        bits = base
        for flip, mask in zip(choices, parts):
            if flip:
                bits ^= mask
        if all(bits & mask in good for mask,good in rules):
            yield bits


def terminal_pieces(faces, triples):
    inc = darts(faces)
    facial = {tuple(sorted(f)) for f in faces if len(f) == 3}
    separator = next((t for t in triples if t not in facial
                      and all(edge in inc for edge in boundary(t))), None)
    if separator is None:
        yield faces
        return
    wall = {tuple(sorted(edge)) for edge in boundary(separator)}
    for cycle in (separator, tuple(reversed(separator))):
        start = inc[cycle[0],cycle[1]]
        indices = {start}
        stack = [start]
        while stack:
            for u,v in boundary(faces[stack.pop()]):
                j = inc[v,u]
                if tuple(sorted((u,v))) not in wall and j not in indices:
                    indices.add(j)
                    stack.append(j)
        side = [faces[i] for i in sorted(indices)] + [tuple(reversed(cycle))]
        yield from terminal_pieces(side, triples)


def partitions(mask):
    """List unlabeled partitions by choosing the block containing the lowest bit."""
    if not mask:
        yield ()
        return
    bit = mask & -mask
    rest = mask ^ bit
    sub = rest
    while True:
        for tail in partitions(rest ^ sub):
            yield (bit | sub,) + tail
        if sub == 0:
            break
        sub = (sub-1) & rest


class Piece:
    def __init__(self, faces, index):
        faces = sorted(faces, key=lambda face:len(face) != 3)
        inc = darts(faces)
        self.triangles = [(index[tuple(sorted(f))], positive(f)) for f in faces if len(f)==3]
        self.nw = len(self.triangles)
        self.w = (1 << self.nw)-1
        self.all = (1 << len(faces))-1
        self.t = self.all ^ self.w
        self.edges = [(i, inc[v,u]) for (u,v),i in inc.items() if u < v]
        self.m = len(self.edges)
        self.internal = [0]*(self.all+1)
        neighbours = [[] for _ in faces]
        for i,j in self.edges:
            neighbours[i].append(1 << j)
            neighbours[j].append(1 << i)
        for s in range(1,self.all+1):
            bit = s & -s
            rest = s ^ bit
            self.internal[s] = self.internal[rest] + sum(bool(rest & j) for j in neighbours[bit.bit_length()-1])
        self.covered = [self.m-self.internal[self.all ^ s] for s in range(self.all+1)]
        self.parts = [p for p in partitions(self.t) if len(p)>=2]

    def accepts(self, bits):
        a = [1+int(bool(bits >> i & 1)==forward) for i,forward in self.triangles]
        totals = [0]*(self.w+1)
        for l in range(1,self.w+1):
            bit = l & -l
            totals[l] = totals[l ^ bit] + a[bit.bit_length()-1]
        if not self.parts:
            return True
        k = self.m-totals[self.w]
        f = {}
        for j in range(1,self.t >> self.nw):
            x = j << self.nw
            f[x] = min(self.covered[x | l]-totals[l] for l in range(self.w+1))-2
        return all(sum(f[x] for x in p)>=k and sum(f[self.t ^ x] for x in p)>=(len(p)-1)*k
                   for p in self.parts)


def accepted(faces, n, *, reverse_splits=False):
    rows = adjacency(n, faces)
    triples = triangles(rows)
    index = {t:i for i,t in enumerate(triples)}
    signs = iter(local_choices(rows, triples))
    first = next(signs,None)
    if first is None:
        return set()
    pieces = [Piece(fs,index) for fs in terminal_pieces(faces,triples[::-1] if reverse_splits else triples)
              if sum(len(f)>3 for f in fs)>=2]
    out = set()
    for bits in chain((first,),signs):
        if all(p.accepts(bits) for p in pieces):
            out.add(bits)
    return out
