"""Realization products and reconstruction, in characteristic two."""
import json
from itertools import product
from matrix import no_box


def run(n):
    coords = list(product(range(2), repeat=2))
    cells = list(product(range(n), repeat=2))
    descriptions, patterns, graphs = {}, {}, set()
    for a in product(coords, repeat=n):
        tests = tuple((a[i][0]*a[j][0]) ^ a[i][1] ^ a[j][1] for i, j in cells)
        nonzero = frozenset(i for i, v in enumerate(tests) if v)
        patterns[nonzero] = tests
        for role in product(range(2), repeat=n):
            if len(set(zip(role, a))) != n:
                continue
            M = [0]*n
            for i, j in cells:
                if role[i] == 1 and role[j] == 0:
                    if a[i][0]*a[j][0] ^ a[i][1] == a[j][1]:
                        M[i] |= 1 << j
                        M[j] |= 1 << i
            g = tuple(M)
            assert no_box(g)
            assert descriptions.setdefault((role, nonzero), g) == g
            for i, j in cells:
                bit = (g[i] >> j) & 1
                k = i*n+j if role[i] else j*n+i
                assert bit == (role[i] != role[j] and k not in nonzero)
            graphs.add(g)
    # Evaluate the product for each set of factors at each realization.
    # Sort by support cardinality and compare the actual triangular matrix.
    order = sorted(patterns, key=len)
    for i, s in enumerate(order):
        for j, t in enumerate(order):
            v = 1
            for k in t:
                v *= patterns[s][k]
            assert v == (t <= s)
            if j >= i:
                assert v == (i == j)
    assert len(graphs) <= len(descriptions) <= 2**n*len(order) <= 2**n*(2*n*n+1)**(2*n)
    return dict(n=n, tuples=4**n, realized_patterns=len(order), role_codes=len(descriptions),
                labelled_graphs=len(graphs), triangular_cells=len(order)**2)


if __name__ == "__main__":
    print(json.dumps([run(n) for n in range(5)], sort_keys=True, indent=2))
