"""Exact finite checks for the three specified readings of Addendum 171.

Run with Python 3.9+ beside verify_carry.py. The two programs are separate
from the Lean proofs. The site weights below are attached to the same 15
places across all admissible divisions of a given passage. They need not
agree between passages. No probabilities or time intervals are involved.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb

from verify_carry import MARKS, divisions, net, representatives

CANON = "ACABDBCECDADEBE"
OTHER = "ABACDCAEDCEBDBE"
N = 15


def profile(labels):
    return tuple(labels.count(m) for m in MARKS)


def site_reading(passage, row):
    """Return the mark assigned to each place and the sites read singly.

    A division is listed from its least cut. Restore the original site
    indices before comparing weights, including the wraparound block.
    """
    word = "".join(row)
    origins = [j for j in range(N) if passage[j:] + passage[:j] == word]
    origin, = origins
    sites = [None] * N
    single = set()
    j = origin
    for block in row:
        color = net(block)
        if len(block) == 1:
            single.add(j % N)
        for letter in block:
            assert passage[j % N] == letter and sites[j % N] is None
            sites[j % N] = color
            j += 1
    assert j == origin + N
    return "".join(sites), single


def equations(left, right):
    """One linear equation per mark, with unknown weights indexed by site."""
    return [[int(a == m) - int(b == m) for a, b in zip(left, right)]
            for m in MARKS]


def full_rank(colors):
    """Gaussian elimination over the rationals, with no tolerance."""
    a = [[Fraction(x) for x in row] for other in colors[1:]
         for row in equations(colors[0], other)]
    rank = 0
    for j in range(N):
        q = next((k for k in range(rank, len(a)) if a[k][j]), None)
        if q is None:
            continue
        a[q], a[rank] = a[rank], a[q]
        pivot = a[rank]
        for k in range(rank + 1, len(a)):
            if a[k][j]:
                c = a[k][j] / pivot[j]
                a[k] = [x - c*y for x, y in zip(a[k], pivot)]
        rank += 1
    return rank


def signed_subsets(colors, size):
    """Check all subsets of the given size, sharing work across prefixes.

    Integer cross-multiplication gives the exact rational row rank. Each
    pivot is nonzero. Per division the five equations sum to zero, so the
    final one can be omitted. Store the full-rank subsets only.
    """
    n = len(colors)
    diff = {(i, j): equations(colors[i], colors[j])[:-1]
            for i, j in combinations(range(n), 2)}

    def extend(basis, rows):
        pivots = basis.copy()
        for row in rows:
            for j in range(N):
                if row[j] == 0:
                    continue
                if j not in pivots:
                    pivots[j] = row
                    break
                pivot = pivots[j]
                row = [pivot[j]*x - row[j]*y for x, y in zip(row, pivot)]
        return pivots

    def search(chosen, basis):
        if len(chosen) == size:
            yield chosen, len(basis)
            return
        remaining = size - len(chosen)
        for j in range(chosen[-1]+1, n-remaining+1):
            yield from search(chosen+(j,), extend(basis, diff[chosen[0], j]))

    ranks = Counter()
    certificates = []
    for i in range(n-size+1):
        for indices, rank in search((i,), {}):
            ranks[rank] += 1
            if rank == N:
                certificates.append(indices)
    assert sum(ranks.values()) == comb(n, size)
    return max(ranks), certificates


def cycle_weights(left, right):
    """A nonzero nonnegative solution for any pair of divisions.

    Use the edge from each mark's first site in the left reading to that
    site's right mark. Iterating in this finite graph gives a directed
    cycle. Assign one unit to each of its edges and zero elsewhere.
    """
    visited = []
    m = MARKS[0]
    while m not in visited:
        visited.append(m)
        m = right[left.index(m)]
    sites = [left.index(x) for x in visited[visited.index(m):]]
    assert len(sites) == len(set(sites)) > 0
    assert Counter(left[j] for j in sites) == Counter(right[j] for j in sites)


def twice(passage, sets):
    """A nonnegative certificate: singleton sites already require ≥2T.

    If each mark has a common total t_m across the selected rows, a site
    that stands alone weighs t_m. Covering at least two distinct singleton
    sites per mark requires twice the weight T = sum(t_m) of all sites.
    """
    union = set().union(*sets)
    return min(profile([passage[j] for j in union])) >= 2


def peel(passage, rows, singles):
    """A second, direct signed certificate using only block constraints.

    Singleton coverage forces a_j = t_{passage[j]}. In a block each mark
    appears at most three times. Subtracting the one net change and dividing
    by two leaves a zero sum over marks appearing at least twice. If one
    term remains after removing known zeros, that term must also vanish.
    """
    assert set.union(*singles) == set(range(N))
    constraints = []
    for row in rows:
        for w in row:
            paired = {m for m in MARKS if w.count(m) >= 2}
            assert all(w.count(m) == int(m == net(w)) + 2*int(m in paired)
                       for m in MARKS)
            constraints.append(paired)
    zero = set()
    while len(zero) < len(MARKS):
        forced = {next(iter(s-zero)) for s in constraints if len(s-zero) == 1}
        assert forced
        zero.update(forced)


def normalized(p):
    return p.translate(str.maketrans("".join(dict.fromkeys(p)), MARKS))


def orbit(p):
    """Rotation, reversal and mark permutation just permute equations/sites."""
    return {normalized(w[j:]+w[:j]) for w in (p, p[::-1]) for j in range(N)}


def inspect(p):
    rows = list(divisions(p))
    assert len(rows) == 16
    # Three different comparisons. Each entry below is ordered A through E.
    primary = {profile([net(w) for w in row]) for row in rows}
    flipped = {profile("".join(row)) for row in rows}
    assert primary == {(1,)*5} and flipped == {(3,)*5}
    colors, singles = zip(*(site_reading(p, row) for row in rows))
    assert len(set(colors)) == 16
    hist = Counter(map(profile, colors))
    assert all(sum(t) == N for t in hist)
    assert full_rank(colors) == N
    peel(p, rows, singles)
    for a, b in combinations(colors, 2):
        cycle_weights(a, b)
    triples = [g for g in combinations(range(16), 3)
               if twice(p, [singles[i] for i in g])]
    if len(hist) == 16:
        assert len(triples) == 15 and hist[(3,)*5] == 1
        assert all(v == 1 for v in hist.values())
    else:
        assert len(hist) == 11 and len(triples) == 48
        assert sorted(hist.values()) == [1]*7 + [2]*3 + [3]
        assert (3,)*5 not in hist
    return rows, colors, singles, hist, triples


def small_certificates(p, signed, nonnegative):
    rows, colors, singles, hist, triples = inspect(p)
    assert nonnegative in triples
    peel(p, [rows[i] for i in signed], [singles[i] for i in signed])
    assert full_rank([colors[i] for i in signed]) == N
    if p == CANON:
        # Four divisions yield at most 4*(4-1) independent equations.
        assert 4*(4-1) < N
        assert signed_subsets(colors, 5) == (N, [signed])
        assert profile(colors[3]) == (3, 3, 3, 3, 3)
        assert profile(colors[1]) == (1, 1, 1, 11, 1)
    else:
        assert signed_subsets(colors, 6) == (14, [])
        rank, witnesses = signed_subsets(colors, 7)
        assert rank == N and len(witnesses) == 24 and signed in witnesses
        assert profile(colors[0]) == profile(colors[1]) == (1, 1, 7, 5, 1)
        assert colors[0] != colors[1]
    print(p, "  Site profiles", len(hist), "  Minimum signed rows", len(signed),
          "  Witness", signed, "  Nonnegative witness", nonnegative)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    reps = set(representatives())
    first, second = orbit(CANON), orbit(OTHER)
    assert (len(first), len(second)) == (6, 30)
    assert first.isdisjoint(second) and first | second == reps
    # Every naming permutes only the five entries of each profile and
    # the five equations per comparison. Check each site arrangement once.
    stats = Counter()
    named = set()
    for p in sorted(reps):
        _, _, _, hist, _ = inspect(p)
        assert len(hist) == (16 if p in first else 11)
        for perm in permutations(MARKS):
            named.add(p.translate(str.maketrans(MARKS, "".join(perm))))
            stats[len(hist)] += 1
    assert len(named) == 4320 and stats == {16: 720, 11: 3600}
    print("Named passages", len(named), "  Primary counts 1 each  Flipped counts 3 each")
    print("Site profiles per passage", dict(sorted(stats.items())),
          "  Rank 15  Nullity 0  Minimum nonnegative rows 3")
    small_certificates(CANON, (0, 2, 9, 12, 14), (0, 10, 15))
    small_certificates(OTHER, (0, 2, 4, 6, 9, 11, 14), (0, 9, 14))


if __name__ == "__main__":
    main()
