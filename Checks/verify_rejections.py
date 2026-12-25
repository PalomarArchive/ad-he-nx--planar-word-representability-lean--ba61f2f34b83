"""Verify rejected sign assignments from local truth tables and explicit dual cuts."""
import json
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path

from criterion import terminal_pieces
from plane_graphs import adjacency, boundary, darts, triangles
from verify_certificates import check, cyclic
from verify_witnesses import records

ROOT = Path(__file__).parent / 'certificates'


@lru_cache(maxsize=None)
def bit_columns(t):
    """Bit b of column j is bit j of assignment b, for every assignment at once."""
    width = 1 << t
    all_bits = (1 << width) - 1
    columns = []
    for j in range(t):
        step = 1 << j
        run = ((1 << step) - 1) << step
        columns.append(run * (all_bits // ((1 << (2 * step)) - 1)))
    return all_bits, columns


def locally_allowed(rows, ts):
    all_bits, columns = bit_columns(len(ts))
    surviving = all_bits
    signs = {}
    for t, col in zip(ts, columns):
        for perm in permutations(t):
            signs[perm] = col if cyclic(t,perm) else all_bits ^ col
    for u,v in combinations(range(len(rows)),2):
        if not rows[u] & (1 << v):
            continue
        common = rows[u] & rows[v]
        neighbours = [w for w in range(len(rows)) if common & (1 << w)]
        for x,y in combinations(neighbours,2):
            if not rows[x] & (1 << y):
                surviving &= ~(signs[u,v,x] ^ signs[u,v,y])
        if not surviving:
            return set()
    for q in combinations(range(len(rows)),4):
        if not all(rows[u] & (1 << v) for u,v in combinations(q,2)):
            continue
        good = 0
        for tail in permutations(q[1:]):
            order = q[:1] + tail
            row = all_bits
            for t in combinations(q,3):
                row &= signs[t] if cyclic(order,t) else all_bits ^ signs[t]
            good |= row
        surviving &= good
    result = set()
    while surviving:
        low = surviving & -surviving
        result.add(low.bit_length()-1)
        surviving ^= low
    return result


def verify_cut(witness, pieces, ts):
    b, vertex_labels, blocks, side, triangular_masks = witness
    key = frozenset(vertex_labels)
    faces = sorted(pieces[key], key=lambda f:(len(f)!=3, f))
    w = sum(len(f)==3 for f in faces)
    t = len(faces)-w
    full = (1 << t)-1
    mask = 0
    for part in blocks:
        check(0 < part <= full and not part & mask,'overlapping or invalid parts')
        mask |= part
    check(len(blocks)>=2 and mask==full and len(blocks)==len(triangular_masks),'invalid partition')
    check(side in (0,1),'invalid inequality')
    inc = darts(faces)
    edges = [(i,inc[v,u]) for (u,v),i in inc.items() if u<v]
    a = []
    for f in faces[:w]:
        tri = tuple(sorted(f))
        a.append(1+int(bool((b >> ts.index(tri)) & 1)==cyclic(tri,f)))
    total = len(edges)-sum(a)
    left = 0
    for part,L in zip(blocks,triangular_masks):
        check(0 <= L < (1 << w),'invalid triangular shore')
        X = full ^ part if side else part
        S = (X << w) | L
        g = sum(bool(S & ((1 << i) | (1 << j))) for i,j in edges)
        left += g - sum(value for i,value in enumerate(a) if L & (1 << i)) - 2
    right = (len(blocks)-1)*total if side else total
    check(left < right,'listed shores do not certify a failure')


def verify():
    contents=json.loads((ROOT/'rejections.json').read_text())
    seen=set()
    count=0
    negative=0
    for n in range(3,10):
        for k,(faces,orders) in enumerate(records(n)):
            rows=adjacency(n,faces)
            ts=triangles(rows)
            expected=locally_allowed(rows,ts)
            positive={sum(1 << j for j,t in enumerate(ts) if cyclic(tuple(map(int,o)),t))
                      for o in orders}
            key=f'{n}/{k}'
            failures=contents.get(key,[])
            if failures:
                seen.add(key)
                pieces={frozenset(v for f in p for v in f):p for p in terminal_pieces(faces,ts)}
                for witness in failures:
                    verify_cut(witness,pieces,ts)
            excluded={w[0] for w in failures}
            check(len(excluded)==len(failures) and not positive & excluded and
                  expected==positive | excluded,'incomplete assignment coverage at '+key)
            negative += not orders
            count += len(failures)
    check(seen==set(contents),'unmatched rejection records')
    print(f'All local truth tables covered; {count} partition certificates and {negative} negative graphs verified.')


if __name__=='__main__':
    verify()
