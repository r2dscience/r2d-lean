"""Independent finite checks of common questions, paired counts and reuse.

Run with Python 3.9+ and the standard library. Cases and positions are
indexed. All enumerations below use the full declared domain.
"""

from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so that all checks remain active.")


def partitions(n):
    """Encode each set partition once by numbering blocks on first use."""
    if n == 0:
        yield ()
        return
    for prefix in partitions(n - 1):
        for block in range(max(prefix, default=-1) + 2):
            yield prefix + (block,)


def factorizable(labels, bits):
    """A single label must never have two answers."""
    return len(set(zip(labels, bits))) == len(set(labels))


def components(k, h):
    """Flood fill the graph of pairs agreeing under either comparison."""
    unseen = set(range(len(k)))
    result = []
    while unseen:
        start = unseen.pop()
        todo = [start]
        part = {start}
        while todo:
            i = todo.pop()
            neighbors = {j for j in unseen if k[i] == k[j] or h[i] == h[j]}
            unseen -= neighbors
            todo.extend(neighbors)
            part.update(neighbors)
        result.append(part)
    return result


def check_common():
    """Count binary predicates admitted by both partitions, including n=0."""
    pairs = questions = accepted = 0
    for n, bell in enumerate((1, 1, 2, 5, 15, 52)):
        labels = list(partitions(n))
        assert len(set(labels)) == len(labels) == bell
        bits = list(product((0, 1), repeat=n))
        for k, h in product(labels, repeat=2):
            parts = components(k, h)
            valid = 0
            for b in bits:
                both = factorizable(k, b) and factorizable(h, b)
                uniform = all(len({b[i] for i in part}) == 1 for part in parts)
                assert both == uniform, (k, h, b)
                valid += both
            assert valid == 2 ** len(parts), (k, h, valid)
            accepted += valid
            pairs += 1
            questions += len(bits)

    # One read admits a conclusive local answer, yet there is no global decoder.
    k, h = (0, 1, 1), (0, 0, 1)
    assert components(k, h) == [{0, 1, 2}]
    assert {ki for ki, hi in zip(k, h) if hi == 1} == {1}
    assert not factorizable(h, k)
    print(f"Common questions, n=0..5: {pairs:,} ordered partition pairs, "
          f"{questions:,} predicate tests, {accepted:,} accepted.")


def check_grouped():
    """Compute the split by cell arithmetic and by direct ordered pairs."""
    tables = splits = 0
    for n in range(6):
        bits = list(product((0, 1), repeat=n))
        for h in partitions(n):
            labels = set(h)
            for p in bits:
                cells = Counter(zip(h, p))
                total = sum(cells[z, 1] * cells[z, 0] for z in labels)
                pairs = [(i, j) for i in range(n) for j in range(n)
                         if p[i] == 1 and p[j] == 0 and h[i] == h[j]]
                assert len(pairs) == total, (h, p)
                assert (total == 0) == factorizable(h, p), (h, p)
                tables += 1
                for u in bits:
                    sub = Counter(zip(h, u, p))
                    same = cross = 0
                    for z, b in product(labels, (0, 1)):
                        same += sub[z, b, 1] * sub[z, b, 0]
                        cross += sub[z, b, 1] * sub[z, 1-b, 0]
                    assert same + cross == total, (h, p, u)
                    assert cross == sum(u[i] != u[j] for i, j in pairs)
                    assert (same == 0) == factorizable(tuple(zip(h, u)), p)
                    splits += 1
    print(f"Opposed pairs, n=0..5: {tables:,} grouped tables, "
          f"{splits:,} binary refinements.")


def check_reuse():
    """Use every singleton as a partner and independently test small encoders."""
    profiles = distinct_pairs = singleton_tests = encoders = working = 0
    for n in range(9):
        words = list(range(1 << n))
        singletons = [1 << i for i in range(n)]
        left, right = {}, {}
        for word in words:
            left[word] = tuple(bool(word & t) for t in singletons)
            right[word] = tuple(bool(t & word) for t in singletons)
            assert left[word] == right[word]
            assert sum(t for t, yes in zip(singletons, left[word]) if yes) == word
            profiles += 1
            singleton_tests += 2 * n
        for x, y in product(words, repeat=2):
            if x != y:
                assert left[x] != left[y] and right[x] != right[y]
                distinct_pairs += 1

        # Relabeling the outputs of either encoder does not affect reuse.
        # Up to those relabelings the encoders are partitions of the profiles.
        if n <= 2:
            for f, g in product(partitions(len(words)), repeat=2):
                observations = [(f[x], g[y]) for x, y in product(words, repeat=2)]
                answers = [bool(x & y) for x, y in product(words, repeat=2)]
                works = factorizable(observations, answers)
                separate = len(set(f)) == len(set(g)) == len(words)
                assert works == separate, (n, f, g)
                encoders += 1
                working += works
    print(f"Singleton reuse, n=0..8: {profiles:,} profiles, "
          f"{singleton_tests:,} left and right tests, "
          f"{distinct_pairs:,} ordered distinct profile pairs separated.")
    print(f"Separate reporting, n=0..2: {encoders:,} encoder pairs up to "
          f"relabeling, {working:,} permit full reuse.")


def check_crossings():
    """Count the dependencies at the declared reference and at history one."""
    # The two entries of a forecast are p(0),p(1). Each response table
    # lists a(0,0), a(0,1), a(1,0), a(1,1), in that order.
    forecasts = [(0, 1), (0, 1), (0, 1), (1, 1)]
    follow, either, bypass = (0, 1, 0, 1), (0, 1, 1, 1), (0, 0, 1, 1)
    first = (follow, bypass, bypass, follow)
    second = (either, bypass, bypass, follow)

    def record(rules):
        return [(p, a[p[0]], a[2+p[1]], a[0], a[1])
                for p, a in zip(forecasts, rules)]

    def routes(rules, h):
        return sum(a[2*h+p[0]] != a[2*h+p[1]]
                   for p, a in zip(forecasts, rules))

    observed = record(first)
    assert record(second) == observed
    assert routes(first, 1) == 1 and routes(second, 1) == 0
    assert first[0][2] == 0 and second[0][2] == 1

    # Enumerate all Boolean response tables independently at all four
    # settings. Retain just the completions matching the entire observation.
    rules = list(product((0, 1), repeat=4))
    histogram = Counter()
    checked = 0
    for candidate in product(rules, repeat=4):
        checked += 1
        if record(candidate) != observed:
            continue
        r = {i for i, p in enumerate(forecasts) if p[0] != p[1]}
        s = {i for i, a in enumerate(candidate) if a[0] != a[1]}
        assert (len(r), len(s), len(r & s)) == (3, 2, 1)
        assert routes(candidate, 0) == 1
        histogram[routes(candidate, 1)] += 1
    assert histogram == {0: 2, 1: 6, 2: 6, 3: 2}
    print(f"Four settings: {checked:,} response families, "
          f"{sum(histogram.values())} match every ordinary and reference row.")
    print("Counts by number of routes at h=1 (0,1,2,3):",
          tuple(histogram[i] for i in range(4)))


if __name__ == "__main__":
    check_common()
    check_grouped()
    check_reuse()
    check_crossings()
    print("All additional checks passed.")
