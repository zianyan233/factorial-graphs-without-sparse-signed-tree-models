"""Every ordered full binary shape through four leaves, and all legal signs."""
from functools import lru_cache
from itertools import combinations
from matrix import variation, no_box, ones
import json


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (("",),)
    return tuple(tuple("0"+u for u in l) + tuple("1"+v for v in r)
                 for k in range(1, n) for l in shapes(k) for r in shapes(n-k))


def strict(u, v):
    return u != v and v.startswith(u)


def cross(s, t):
    return (any(strict(u, v) for u in s for v in t)
            and any(strict(v, u) for u in s for v in t))


def subsets(pair, chosen=()):
    if not pair:
        yield chosen
        return
    s = pair[0]
    yield from subsets(pair[1:], chosen)
    yield from subsets([t for t in pair[1:] if not cross(s, t)], chosen+(s,))


def catalog(n):
    cells = tuple(combinations(range(n), 2))
    statistics = {}
    for code in range(1 << len(cells)):
        rows = [0]*n
        for b, (x, y) in enumerate(cells):
            if code >> b & 1:
                rows[x] |= 1 << y
                rows[y] |= 1 << x
        statistics[code] = (variation(rows), no_box(rows), ones(rows)//2)
    return cells, statistics


def run(n):
    cells, stats = catalog(n)
    count = pairs = free = formal = both = 0
    minima = {}
    maxwidth = 0
    for leaves in shapes(n):
        nodes = sorted({v[:k] for v in leaves for k in range(len(v)+1)})
        desc = {u: frozenset(i for i, x in enumerate(leaves) if x.startswith(u))
                for u in nodes}
        assert len(set(desc.values())) == len(nodes)
        family = [(a, b) for a, b in combinations(nodes, 2)
                  if not a.startswith(b) and not b.startswith(a)]
        maxwidth = max(maxwidth, len(family))
        for model in subsets(family):
            pairs += 1
            p = len(model)
            # Independently evaluate the official nearest ancestor-pair rule
            # by addresses, not by interval masks or cardinalities.
            nearest = [0]*p
            for bit, (i, j) in enumerate(cells):
                hits = [(a, b, k) for k, (x, y) in enumerate(model)
                        for a, b in ((x, y), (y, x))
                        if leaves[i].startswith(a) and leaves[j].startswith(b)]
                if hits:
                    tops = [k for a, b, k in hits
                            if not any(k != l and u.startswith(a) and v.startswith(b)
                                       for u, v, l in hits)]
                    assert len(tops) == 1
                    nearest[tops[0]] |= 1 << bit
            # Compute the alternative interval representation without the DFS order.
            sides = sorted({desc[v] for s in model for v in s},
                           key=lambda x: (len(x), sorted(x)))
            order = list(reversed(range(n)))
            for side in sides:
                order.sort(key=lambda i: i not in side)
            for side in sides:
                pos = [order.index(x) for x in side]
                assert max(pos)-min(pos)+1 == len(pos)
            masks = [sum(1 << b for b, (i, j) in enumerate(cells)
                         if (i in desc[u] and j in desc[v]) or
                            (j in desc[u] and i in desc[v])) for u, v in model]
            outer = sorted(range(p), key=lambda k: -sum(len(desc[u]) for u in model[k]))
            for positive in range(1 << p):
                code = sum(nearest[k] for k in range(p) if positive >> k & 1)
                repaint = 0
                for k in outer:
                    if positive >> k & 1:
                        repaint |= masks[k]
                    else:
                        repaint &= ~masks[k]
                assert code == repaint
                minima[code] = min(minima.get(code, p), p)
                var, clean, m = stats[code]
                assert var <= 8*p
                if clean:
                    assert m <= n+p
                    free += 1
                count += 1
                formal += p
                both += 0 < positive < (1 << p)-1
    assert len(minima) == len(stats)
    return dict(n=n, shapes=len(shapes(n)), maximum_candidate_pairs=maxwidth,
                unsigned_families=pairs, signed_models=count, mixed_sign_models=both,
                pair_occurrences=formal, c4_free_models=free, distinct_graphs=len(minima),
                largest_optimum=max(minima.values()))


if __name__ == "__main__":
    print(json.dumps([run(n) for n in range(1, 5)], sort_keys=True, indent=2))
