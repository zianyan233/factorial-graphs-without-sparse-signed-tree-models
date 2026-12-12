"""Exact finite windows and mixed differences; standard library only."""
from itertools import permutations, product
import json

if not __debug__:
    raise RuntimeError("Run without -O")


def local(a, b, c, d):
    return abs(a - b - c + d) + 2 * (a*b + a*c + b*d + c*d) - (a+b+c+d)


def ones(a):
    return sum(row.bit_count() for row in a)


def direct(a, s):
    return sum(abs(((r >> j) & 1) - ((a[s[i]] >> j) & 1)
                   - ((r >> sj) & 1) + ((a[s[i]] >> sj) & 1))
               for i, r in enumerate(a) for j, sj in enumerate(s))


def variation(rows):
    # A_i - A_(i+1) has values -1,0,1. Its variation is the sum of the
    # variations of its positive and negative indicators, including ±2 jumps.
    n = len(rows)
    def switches(mask):
        return (mask ^ ((mask >> 1) | ((mask & 1) << (n-1)))).bit_count()
    return sum(switches(r & ~t) + switches(t & ~r)
               for r, t in zip(rows, rows[1:] + rows[:1]))


def no_box(rows):
    return all((r & t).bit_count() <= 1 for i, r in enumerate(rows) for t in rows[:i])


def run():
    gaps = [local(*x) for x in product(range(2), repeat=4)]
    assert min(gaps) == 0
    n = 4
    perm = [s for s in permutations(range(n)) if all(x != y for x, y in enumerate(s))]
    cycle = (1, 2, 3, 0)
    valid = eq = max_mass = tested = 0
    for a in product(range(1 << n), repeat=n):
        tested += 1
        assert variation(a) == direct(a, cycle)
        if not no_box(a):
            continue
        valid += 1
        m = ones(a)
        max_mass = max(max_mass, m)
        for s in perm:
            v = direct(a, s)
            assert 4*m <= v + 8*n
            eq += 4*m == v + 8*n
    return dict(local_windows=len(gaps), local_equalities=gaps.count(0),
                binary_matrices=tested, no_box_matrices=valid, largest_mass=max_mass,
                derangements=len(perm), global_checks=len(perm)*valid, global_equalities=eq)


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
