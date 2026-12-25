"""Recompute reference counts instead of accepting precomputed classifications."""
import argparse
import json
from pathlib import Path
from itertools import permutations, zip_longest
from plane_graphs import census, adjacency, triangles
from criterion import accepted
from order_oracle import OrderOracle
from verify_witnesses import records, certified_patterns

def path_prescriptions(rows, triples):
    """Third check by DAG reachability, without listing or testing cycles."""
    n = len(rows)
    out = set()
    for order in permutations(range(n)):
        reach = [1 << v for v in range(n)]
        later = 0
        for v in reversed(order):
            children = rows[v] & later
            while children:
                bit = children & -children
                children ^= bit
                reach[v] |= reach[bit.bit_length()-1]
            later |= 1 << v
        # A missing comparable pair x,y lies on a forbidden path exactly
        # when some ancestor of x is adjacent to a descendant of y.
        valid = True
        for x in order:
            missing = reach[x] & ~(rows[x] | (1 << x))
            if not missing:
                continue
            endpoints = 0
            for a in order:
                if reach[a] >> x & 1:
                    endpoints |= rows[a]
            while missing:
                bit = missing & -missing
                missing ^= bit
                if endpoints & reach[bit.bit_length()-1]:
                    valid = False
                    break
            if not valid:
                break
        if valid:
            rank = [order.index(u) for u in range(n)]
            mask = sum(1 << i for i,(u,v,w) in enumerate(triples)
                       if (rank[v]-rank[u]) % n < (rank[w]-rank[u]) % n)
            out.add(mask)
    return out


def run(n):
    oracle = OrderOracle(n)
    result = dict(n=n, graphs=0, positive=0, negative=0, prescriptions=0, realizable=0)
    for fs, record in zip_longest(census(n),records(n)):
        if fs is None or record is None or tuple(fs) != record[0]:
            raise ValueError('graph certificate differs from generated census')
        recorded, _ = certified_patterns(n,*record)
        rows = adjacency(n,fs)
        triples = triangles(rows)
        direct = set(oracle.witnesses(rows,triples))
        criterion = accepted(fs,n)
        if direct != recorded:
            raise ValueError(('certificate differs from exhaustive order search',fs))
        if direct != criterion:
            raise ValueError(('sign disagreement',fs,sorted(direct ^ criterion)))
        if n <= 7 and path_prescriptions(rows,triples) != direct:
            raise ValueError(('directed-path disagreement',fs))
        result['prescriptions'] += 1 << len(triples)
        result['realizable'] += len(direct)
        result['graphs'] += 1
        result['positive' if direct else 'negative'] += 1
    oracle.cyclic.cache_clear()
    return result

if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--orders', type=int, nargs='+', choices=range(3,10), default=list(range(3,9)))
    options = parser.parse_args()
    reference = Path(__file__).parent/'certificates'/'census.json'
    expected = {e['n']:e for e in json.loads(reference.read_text())}
    for n in options.orders:
        result=run(n)
        print(json.dumps(result),flush=True)
        if result != expected[n]:
            raise ValueError('reference counts differ')
