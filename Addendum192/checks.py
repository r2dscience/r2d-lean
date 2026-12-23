"""Check nested readings on labelled finite domains, using Python 3.10+.

Represent a sum of logarithms by the product of their positive rational
arguments. Neither the logarithms nor the normalization by N need rounding.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import prod


def partitions(n):
    """Restricted growth words label blocks in order of first occurrence."""
    if n == 1:
        yield (0,)
        return
    for prefix in partitions(n - 1):
        for label in range(max(prefix) + 2):
            yield prefix + (label,)


def coarsens(x, y):
    """Every block of x is contained in a single block of y."""
    image = {}
    return all(image.setdefault(a, b) == b for a, b in zip(x, y, strict=True))


def widths(reading):
    counts = Counter(reading)
    return tuple(counts[a] for a in reading)


def sigma(w, j):
    return 1 if w > j else -1


def score(rho, a, b):
    return a*a + b*b + 2*rho*a*b


@cache
def threshold_step(n, w, v):
    """Check each distinct width comparison once, including unchanged tests."""
    assert 1 <= w <= v <= n
    tests = range(1, n)
    flips = frozenset(j for j in tests if sigma(w, j) != sigma(v, j))
    assert flips == frozenset(range(w, v))
    factors = {j: F(j + 1, j) for j in tests}
    ratio = prod((factors[j] for j in flips), start=F(1))
    assert ratio == F(v, w)

    # Both triplets include the crossover and its two reciprocal rescalings.
    for base in (F(1), F(2)):
        for q, g in ((base, base), (2*base, base/2), (base/2, 2*base)):
            assert q*g == base**2
            for rho in (F(1), F(1, 2)):
                scale = 4*rho*q*g
                weighted = F(1)
                for j in tests:
                    delta = (score(rho, q*sigma(v, j), g)
                             - score(rho, q*sigma(w, j), g))
                    assert delta == (scale if j in flips else 0)
                    # Integer exponents here keep the weighted score exact.
                    assert delta.denominator == 1
                    weighted *= factors[j] ** delta.numerator
                assert scale.denominator == 1
                assert weighted == ratio ** scale.numerator
    return flips, ratio


def comparison(x, y):
    """Index each changed test by both the realization and the threshold."""
    assert coarsens(x, y)
    wx, wy = widths(x), widths(y)
    changes = set()
    ratio = F(1)
    for i, (w, v) in enumerate(zip(wx, wy, strict=True)):
        flips, local = threshold_step(len(x), w, v)
        old = {j for j in range(len(x)) if x[i] == x[j]}
        new = {j for j in range(len(y)) if y[i] == y[j]}
        assert old <= new and len(new - old) == len(flips)
        changes.update((i, j) for j in flips)
        ratio *= local
    assert ratio == F(prod(wy), prod(wx))
    return changes, ratio


def enumerate_chains(n):
    readings = list(partitions(n))
    assert len(set(readings)) == len(readings) == (1, 2, 5, 15, 52, 203)[n - 1]
    above = {x: [y for y in readings if coarsens(x, y)] for x in readings}
    steps = {(x, y): comparison(x, y) for x in readings for y in above[x]}
    triples = 0
    for (x, y), (left, rxy) in steps.items():
        def edges(x0, x1):
            return {(i,j) for i in range(n) for j in range(n)
                    if x0[j] != x0[i] and x1[i] == x1[j]}
        for z in above[y]:
            right, ryz = steps[y, z]
            direct, rxz = steps[x, z]
            assert left.isdisjoint(right)
            assert left | right == direct
            assert rxy * ryz == rxz
            first, second = edges(x,y), edges(y,z)
            assert first.isdisjoint(second) and first | second == edges(x,z)
            triples += 1
    return len(readings), len(steps), triples


def examples():
    x, y = "abcc", "uuvv"
    changed, ratio = comparison(x, y)
    assert changed == {(0, 1), (1, 1)}
    assert (prod(widths(x)), prod(widths(y)), ratio) == (4, 16, 4)
    print("Four realizations, abcc to uuvv. T_Y/T_X = 16/4 = 4.")
    print("Two tests change. The mean logarithmic gain is ln(4)/4 = ln(2)/2.")

    x, y = (12,)*15 + (34,)*15, (0,)*30
    changed, ratio = comparison(x, y)
    assert changed == {(i, j) for i in range(30) for j in range(15, 30)}
    assert ratio == 2**30
    print("Two classes of 15 merge into one of 30. T_Y/T_X = 2^30.")
    print("All 30 realizations change at thresholds 15 through 29.")
    print("The mean logarithmic gain is ln(2).")


def extra_examples():
    a = tuple(i // 15 for i in range(60))
    b = tuple(i // 30 for i in range(60))
    c = (0,) * 60
    x, y = comparison(a, b), comparison(b, c)
    assert len(x[0]) == 900 and len(y[0]) == 1800
    assert x[1] == y[1] == 2**60 and x[0].isdisjoint(y[0])
    print("On one domain of 60, 900 then 1800 new ordered pairs give equal log gains.")
    pair_totals = [comparison("abc", y)[1] for y in ("aab", "aba", "abb")]
    triple_total = comparison("abc", "aaa")[1]
    assert prod(pair_totals) == 64 > triple_total == 27
    print("Three singleton classes. The separate two-way mergers give 64 versus 27 for all three.")
    changes = [(2*q+4*g)**2 - (q+2*g)**2 for q,g in
               ((F(1), F(1)), (F(2),F(1,2)), (F(1,2),F(2)))]
    assert changes == [27, 27, F(243,4)]
    print("The three scalar differences are 27, 27, 243/4.")
    def alternative(a, b):
        return score(F(1, 1+(abs(a*b)-1)**2), a, b)
    assert alternative(-1,1) == 0 and alternative(1,1) == 4
    assert alternative(3,0) == 9 and alternative(2,1) == 7
    assert alternative(-2,2) == F(36,5)
    for n in range(1,21):
        q = F(n,7)
        g = 1/q
        assert alternative(q,g) - alternative(-q,g) == 4
    print("Cancellation can pass even when a later offset gives 9 and 7.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    print("All nested readings, including equality")
    print("N   partitions   pairs   triples")
    pairs_total = triples_total = 0
    for n in range(1, 7):
        count, pairs, triples = enumerate_chains(n)
        pairs_total += pairs
        triples_total += triples
        print(f"{n}   {count:10d}   {pairs:5d}   {triples:7d}")
    assert (pairs_total, triples_total) == (2905, 14400)
    print(f"Totals {pairs_total} nested pairs and {triples_total} nested triples.")
    print("Each changed test flips once across a chain. Unchanged tests never flip.")
    print("Products recover v/w per realization and T_Y/T_X across the domain.")
    examples()
    extra_examples()
    print("For qg = 1 and 4, tested q/g = 1, 4 and 1/4.")
    print("Per flip, rho = 1 gives 4qg and rho = 1/2 gives 2qg.")
    print("Every unchanged test gives zero. All exact checks passed.")


if __name__ == "__main__":
    main()
