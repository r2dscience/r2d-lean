"""Independent finite checks of the six-postulate study. Python 3.9+."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def controls():
    out = {}
    for c, s, h, r, g, distinguish in product((1, 2), (1, 2), (2, 4),
                                               (1, 2), (2, 4), (False, True)):
        # The ratio of the actual state counts is constant for all copy scales.
        a, b = 10, 10*c
        p1 = F(b, a) == 1
        p2 = F(b*s, a) == 2*F(b, a) and F(a, b) == 1/F(b, a)
        p3 = F(1, h) == F(1, 4)
        p4 = 2 == 2**r
        p5 = all(F(g**(j+1), g**j) == h for j in (0, 1))
        labels = (0, 1, 2 if distinguish else 0)
        tag = (p1, p2, p3, p4, p5, labels[0] != labels[-1])
        assert tag not in out
        out[tag] = c, s, h, r, g, distinguish
    assert len(out) == 64
    print("Count tables 64   Distinct outcomes", len(out))


def subsets(pool):
    for r in range(1, len(pool)+1):
        yield from combinations(pool, r)


def exchange(i, k, restrict):
    all_sites = frozenset(range(i+k))
    def sets(r):
        return tuple(map(frozenset, combinations(all_sites, r)))
    high = tuple(product(sets(k), repeat=2))
    low = tuple(product(sets(k+1), sets(k-1)))
    marks = {x: [(x[0] | {a}, x[1] - {b}) for a in all_sites - x[0]
                 for b in x[1]] for x in high}
    d, u = i*k, (i+1)*(k+1)
    assert all(len(v) == d for v in marks.values())
    assert Counter(y for v in marks.values() for y in v) == Counter({y: u for y in low})
    cases = Counter()
    if restrict:
        for P in subsets(high):
            hits = Counter(y for x in P for y in marks[x])
            for Q in subsets(low):
                if not hits.keys() <= set(Q):
                    continue
                a = max(hits.values())
                hist = {hits[y] for y in Q}
                p3 = F(len(Q),len(P)) == F(d,u)
                p5 = F(a,d) == F(len(P),len(Q))
                assert p3 == (hist == {u})
                assert p5 == (len(hist) == 1)
                cases[p3,p5] += 1
    return cases


def rank(rows):
    # Test whether a row of ones lies in the span of the tested pair sums.
    basis = {}
    for row in rows:
        v = list(map(F, row))
        for j in range(len(v)):
            value = v[j]
            if value == 0:
                continue
            if j not in basis:
                basis[j] = [x/value for x in v]
                break
            v = [x-value*y for x, y in zip(v, basis[j])]
    return len(basis)


def pair_tests(n):
    edges = list(combinations(range(n), 2))
    bad = [x for x in product((-1,0,1),repeat=n) if sum(x)]
    successes = total = 0
    for E in [()] + list(subsets(edges)):
        rows = [[int(j in e) for j in range(n)] for e in E]
        invariant = rank(rows) == rank(rows + [[1]*n])
        balanced = not any(all(x[i]+x[j] == 0 for i,j in E) for x in bad)
        assert invariant == balanced
        successes += int(invariant)
        total += 1
    return total,successes


def family():
    runs = 0
    for i,k,d,n in product(range(1,9),repeat=4):
        high = comb(i+k,k)**2
        low = comb(i+k,k+1)*comb(i+k,k-1)
        assert F(low,high) == F(i*k,(i+1)*(k+1))
        # Logs compared multiplicatively throughout.
        B = F((i+1)*(k+1),i*k)
        assert B == F(high,low)
        A = F(1)
        for x,y,a,b,p,q in [(k,i,k,k+1,k,k+1),(i,k,d,d+1,k+1,k)]:
            assert min(p,q) == k
            occ = F(y*n,x*n)
            assert occ == F(y,x)
            slots = F(y*n*b*k,x*n*a*k)
            bias = F(b*q,a*p) / F(q,p)
            assert slots == occ*bias
            A *= bias
        assert A == F(k+1,k)*F(d+1,d)
        assert (A == B) == (d == i)
        runs += 1
    print("Joint parameter tuples",runs)


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions.")
    controls()
    stats = Counter()
    for i,k in product(range(1,5),repeat=2):
        stats += exchange(i,k,i+k <= 3)
    assert stats[False,True] and stats[True,True] and stats[False,False]
    print("Forward-closed selections",sum(stats.values()),"  P3 and P5",stats[True,True],
          "  P5 alone",stats[False,True],"  Neither",stats[False,False])
    graph = [pair_tests(n) for n in range(1,6)]
    print("Pair graphs",sum(n for n,_ in graph),"  Forcing equal totals",sum(x for _,x in graph))
    family()
    print("Six-postulate finite cross-checks passed.")


if __name__ == "__main__":
    main()
