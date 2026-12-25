"""Check finite local order tables, an obstruction, and parametric family instances."""
import json
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
from plane_graphs import boundary

ROOT = Path(__file__).parent / 'certificates'

def check(condition, message):
    if not condition:
        raise ValueError(message)

def cyclic(order, triple):
    a,b,c = map(order.index,triple)
    return (b-a) % len(order) < (c-a) % len(order)

def local_table():
    faces = [(1,2,3),(0,3,2),(0,1,3),(0,2,1)]
    rows=[]
    for tail in permutations(range(1,4)):
        order = (0,)+tail
        signs = ''.join('+' if cyclic(order,f) else '-' for f in faces)
        same = cyclic(order,(0,1,2)) == cyclic(order,(0,1,3))
        # In K4 minus edge 23, paths along 0,2,1,3,0 are the only possible shortcuts.
        diamond_edges = {frozenset(p) for p in combinations(range(4),2) if p!=(2,3)}
        increasing_path = all(frozenset(e) in diamond_edges for e in zip(order,order[1:]))
        shortcut = increasing_path and frozenset((order[-1],order[0])) in diamond_edges
        check(same != shortcut,'diamond lookup failed')
        rows.append(dict(order=''.join(map(str,order)), face_signs=signs, diamond_valid=same))
    check({r['face_signs'] for r in rows} == {''.join(s) for s in product('+-',repeat=4) if s.count('+')==2},
          'tetrahedral patterns')
    return rows

def sphere(faces):
    dirs = Counter(d for face in faces for d in boundary(tuple(face)))
    check(all(len(f)==len(set(f)) >= 3 for f in faces),'nonsimple face')
    check(all(u!=v and k==1 and dirs[v,u]==1 for (u,v),k in dirs.items()),'unpaired dart')
    vertices = {u for u,v in dirs}
    check(len(vertices)-len(dirs)//2+len(faces)==2, 'Euler characteristic')
    # The link at each vertex must be a single cyclic order of its neighbours.
    links = defaultdict(dict)
    for f in faces:
        for i,u in enumerate(f):
            links[u][f[i-1]] = f[(i+1)%len(f)]
    for u,link in links.items():
        first=next(iter(link))
        seen=set()
        v=first
        while v not in seen:
            seen.add(v)
            v=link[v]
        check(v==first and seen==set(link),'disconnected vertex link')
    stack=[next(iter(vertices))]
    reached=set(stack)
    while stack:
        for v in links[stack.pop()]:
            if v not in reached:
                reached.add(v)
                stack.append(v)
    check(reached==vertices,'disconnected embedding')
    return {tuple(sorted(e)) for e in dirs}

def check_example():
    data=json.loads((ROOT/'seven-vertex.json').read_text())
    faces=data['faces']
    edges=sphere(faces)
    vertices=sorted({u for e in edges for u in e})
    triples=[t for t in combinations(vertices,3) if set(combinations(t,2)) <= edges]
    tri_faces={tuple(sorted(f)):f for f in faces if len(f)==3}
    check(len(vertices)==7 and len(edges)==12 and len(triples)==4 and set(triples)==set(tri_faces),'example counts')
    quads=sorted(len(f) for f in faces if len(f)>3)
    check(quads==[4,4,4],'nontriangular degrees')
    totals=[]
    for choices in product((False,True),repeat=len(triples)):
        prescribed={t:t if pos else tuple(reversed(t)) for t,pos in zip(triples,choices)}
        valid=True
        for u,v in edges:
            neighbours=[w for w in vertices if tuple(sorted((u,w))) in edges and tuple(sorted((v,w))) in edges]
            for x,y in combinations(neighbours,2):
                if tuple(sorted((x,y))) in edges: continue
                p,q = (u,v,x),(u,v,y)
                if cyclic(prescribed[tuple(sorted(p))],p) != cyclic(prescribed[tuple(sorted(q))],q):
                    valid=False
        if valid:
            totals.append(sum(1+cyclic(prescribed[t],f) for t,f in tri_faces.items()))
    check(sorted(totals)==data['triangular_totals']==[5,7],'triangle totals')
    remaining={len(edges)-x for x in totals}
    allowed={sum(x) for x in product(*(range(2,d-1) for d in quads))}
    check(remaining.isdisjoint(allowed),'outdegree obstruction')

def family(t):
    """Left facial boundaries of the graph in Theorem 8."""
    check(t >= 3, 't must be at least three')
    H = 0
    V = list(range(1, t + 1))
    A = list(range(t + 1, 2*t + 1))
    B = list(range(2*t + 1, 3*t + 1))
    colors = {H: 0, **dict.fromkeys(V, 0), **dict.fromkeys(A, 1), **dict.fromkeys(B, 2)}
    faces = [(H, A[i], B[i]) for i in range(t)]
    faces += [(H, B[i-1], A[i]) for i in range(t)]
    faces += [(V[i], A[i], B[i-1]) for i in range(t)]
    faces += [(V[i], V[i+1], B[i], A[i]) for i in range(t-1)]
    faces.append(tuple(reversed(V)) + (B[-1], A[-1]))
    return faces, colors

def check_family(t):
    faces, colors = family(t)
    edges = sphere(faces)
    check(len(colors) == 3*t+1 and len(edges) == 7*t-1, 'wheel counts')
    check([len(f) for f in faces] == [3]*(3*t)+[4]*(t-1)+[t+2], 'face lengths')
    triangles = {tuple(sorted(f)) for f in faces[:3*t]}
    adj = defaultdict(set)
    for u,v in edges:
        adj[u].add(v)
        adj[v].add(u)
    actual = {tuple(sorted((u,v,x))) for u,v in edges for x in adj[u] & adj[v]}
    check(len(triangles) == 3*t and actual == triangles, 'facial triangles')
    check(all({colors[x] for x in f} == {0,1,2} for f in triangles), 'triangle colors')
    demands = [sum(colors[x]<colors[y] for x,y in boundary(f)) for f in faces[:3*t]]
    check(demands == [2]*t + [1]*t + [2]*t, 'triangular demands')
    seen = {next(iter(triangles))}
    while True:
        larger = seen | {f for f in triangles if any(len(set(f) & set(g)) == 2 for g in seen)}
        if larger == seen:
            break
        seen = larger
    check(seen == triangles, 'triangle adjacency')

if __name__ == '__main__':
    check(local_table() == json.loads((ROOT/'local-orders.json').read_text()), 'order certificate mismatch')
    check_example()
    for t in range(3,11):
        check_family(t)
    print('Verified six local orders, the seven-vertex obstruction and Theorem 8 graphs for t = 3 through 10.')
