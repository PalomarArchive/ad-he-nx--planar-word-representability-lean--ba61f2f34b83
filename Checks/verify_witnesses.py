"""Check the supplied positive orders by enumerating directed paths."""
import argparse
import json
from itertools import combinations
from pathlib import Path
from verify_certificates import check, cyclic, sphere

ROOT = Path(__file__).parent / 'certificates'

def certified_patterns(n, faces, orders):
    edges = sphere(faces)
    vertices = set(range(n))
    check(vertices == {u for uv in edges for u in uv}, 'vertex labels')
    triples = [t for t in combinations(range(n),3) if set(combinations(t,2)) <= edges]
    patterns = set()
    for word in orders:
        order = tuple(map(int,word))
        check(len(order)==n and set(order)==vertices and order[0]==0, 'invalid order')
        rank = {u:j for j,u in enumerate(order)}
        next_vertices = {u:[] for u in vertices}
        for x,y in edges:
            if rank[x]>rank[y]:
                x,y=y,x
            next_vertices[x].append(y)
        def check_paths(path, is_clique):
            for v in next_vertices[path[-1]]:
                new_clique = is_clique and all(tuple(sorted((u,v))) in edges for u in path[:-1])
                if not new_clique and tuple(sorted((path[0],v))) in edges:
                    raise ValueError(('shortcut in certificate',path+(v,),word))
                check_paths(path+(v,),new_clique)
        for u in vertices:
            check_paths((u,),True)
        pattern=sum(1<<j for j,t in enumerate(triples) if cyclic(order,t))
        check(pattern not in patterns,'duplicate sign assignment in certificate')
        patterns.add(pattern)
    return patterns,len(triples)


def records(n):
    with (ROOT/f'orders-{n}.jsonl').open() as stream:
        for line in stream:
            row = json.loads(line)
            yield tuple(tuple(map(int,s)) for s in row['faces']),row['orders']


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--orders',type=int,nargs='+',choices=range(3,10),default=list(range(3,10)))
    options=parser.parse_args()
    expected={d['n']:d for d in json.loads((ROOT/'census.json').read_text())}
    for n in options.orders:
        result=dict(n=n,graphs=0,positive=0,negative=0,prescriptions=0,realizable=0)
        for faces,orders in records(n):
            patterns,t=certified_patterns(n,faces,orders)
            result['graphs']+=1
            result['positive' if patterns else 'negative']+=1
            result['realizable']+=len(patterns)
            result['prescriptions']+=1<<t
        check(result==expected[n], 'witness totals')
        print(f"{n} vertices: {result['realizable']} positive prescriptions verified.",flush=True)
