"""Finite affine charts over binary fields, by exact polynomial arithmetic."""
import json
from itertools import product
from matrix import direct, variation, ones, no_box


def mod(x, p):
    while x.bit_length() >= p.bit_length():
        x ^= p << (x.bit_length()-p.bit_length())
    return x


def product_table(d):
    q = 1 << d
    poly = next(p for p in range(q, 2*q)
                if all(mod(p, z) for z in range(2, 1 << (d//2+1))))
    # Reducibility would supply a monic factor of degree at most floor(d/2).
    def multiply(x, y):
        v = 0
        for i in range(d):
            if y >> i & 1:
                v ^= x << i
        return mod(v, poly)
    table = [[multiply(x, y) for y in range(q)] for x in range(q)]
    for x in range(1, q):
        assert sorted(table[x]) == list(range(q))
    for x, y, z in product(range(q), repeat=3):
        assert table[x][y] == table[y][x]
        assert table[x][1] == x
        assert table[x][table[y][z]] == table[table[x][y]][z]
        assert table[x][y ^ z] == table[x][y] ^ table[x][z]
    return poly, table


def chart(d):
    q = 1 << d
    n = 2*q*q
    poly, mul = product_table(d)
    coords = list(product(range(q), repeat=2))
    point = {c: i for i, c in enumerate(coords)}
    line = {c: i+len(point) for i, c in enumerate(coords)}
    edges = {(u, v) for (x, y), u in point.items()
             for (a, b), v in line.items() if mul[x][a] ^ b == y}
    assert len(edges) == q**3
    rows = [0]*n
    for i, j in edges:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    assert ones(rows) == 2*q**3 and no_box(rows)
    assert all(v.bit_count() == q for v in rows)
    # A positive-pair upper bound. On each shore non-singleton groups are
    # disjoint. Their cross-products are edge-disjoint, excluding crossings.
    groups = [([point[x, b] for x in range(q)], [line[0, b]]) for b in range(q)]
    groups += [([point[0, b]], [line[a, b] for a in range(1, q)]) for b in range(q)]
    for x in range(2):
        sets = [set(g[x]) for g in groups if len(g[x]) > 1]
        assert len(set.union(*sets) if sets else set()) == sum(map(len, sets))
    used = set()
    for P, L in groups:
        e = set(product(P, L))
        assert e <= edges and used.isdisjoint(e)
        used.update(e)
    upper = len(groups) + len(edges-used)
    assert upper == q**3 - n + 3*q
    # Five orderings, including interleaving and a shuffle by bit reversal.
    rank = [i for i in range(n)]
    orders = [rank, sorted(rank, key=lambda x: x % (q*q)),
              sorted(rank, key=lambda x: (x % q, x // q)),
              sorted(rank, key=lambda x: int(f"{x:0{2*d+1}b}"[::-1], 2)),
              [(5*x+3) % n for x in rank]]
    variations = []
    for order in orders:
        assert sorted(order) == rank
        index = {x: i for i, x in enumerate(order)}
        ordered = [0]*n
        for x, y in edges:
            i, j = index[x], index[y]
            ordered[i] |= 1 << j
            ordered[j] |= 1 << i
        cost = variation(ordered)
        if q <= 8:
            assert direct(ordered, list(range(1,n))+[0]) == cost
        assert 8*q**3 <= cost + 8*n
        variations.append(cost)
    return dict(d=d, q=q, irreducible_binary=bin(poly), vertices=n,
                edges=len(edges), variation=variations,
                pair_lower_bound=q**3-n, explicit_positive_pairs=upper)


if __name__ == "__main__":
    print(json.dumps([chart(d) for d in range(1, 6)], sort_keys=True, indent=2))
