"""Directly test every circular vertex order against all simple nonclique cycles."""
from functools import lru_cache
from itertools import permutations


class OrderOracle:
    def __init__(self, n):
        self.n = n
        self.orders = []
        size = 1
        for k in range(1, n):
            size *= k
        self.all = (1 << size) - 1
        triples = {(u, v, w): bytearray((size+7)//8) for u in range(n)
                   for v in range(u+1, n) for w in range(v+1, n)}
        for k, tail in enumerate(permutations(range(1, n))):
            order = (0,) + tail
            self.orders.append(''.join(map(str,order)))
            rank = [order.index(u) for u in range(n)]
            for (u, v, w), vector in triples.items():
                if (rank[v] - rank[u]) % n < (rank[w] - rank[u]) % n:
                    vector[k//8] |= 1 << (k%8)
        self.forward = {}
        for (u, v, w), vector in triples.items():
            mask = int.from_bytes(vector, 'little')
            for a,b,c in ((u,v,w), (v,w,u), (w,u,v)):
                self.forward[a,b,c] = mask
                self.forward[a,c,b] = self.all ^ mask

    @lru_cache(maxsize=25000)
    def cyclic(self, cycle):
        mask = self.all
        for v, w in zip(cycle[1:], cycle[2:]):
            mask &= self.forward[cycle[0], v, w]
        return mask

    def feasible_orders(self, rows):
        valid = self.all
        def extend(path, used, clique):
            nonlocal valid
            last = path[-1]
            if len(path) >= 4 and not clique and (rows[last] >> path[0]) & 1:
                valid &= ~self.cyclic(path)
            available = rows[last] & ~used & ~((1 << (path[0]+1)) - 1)
            while valid and available:
                bit = available & -available
                available ^= bit
                v = bit.bit_length()-1
                extend(path + (v,), used | bit, clique and (rows[v] & used) == used)
        for v in range(len(rows)):
            extend((v,), 1 << v, True)
        return valid

    def witnesses(self, rows, triples):
        valid = self.feasible_orders(rows)
        signs = {0:valid} if valid else {}
        for i, t in enumerate(triples):
            forward = self.forward[t]
            new = {}
            for bits, valid in signs.items():
                if valid & ~forward:
                    new[bits] = valid & ~forward
                if valid & forward:
                    new[bits | 1 << i] = valid & forward
            signs = new
        return {bits:self.orders[(mask & -mask).bit_length()-1] for bits,mask in signs.items()}
