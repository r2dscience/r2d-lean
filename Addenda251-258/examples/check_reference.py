"""Finite checks for Enclosing multiplicity and the absolute shtuka.

Plain Python 3. These test the finite partitions and digit operations only.
They neither construct the ambient chart system nor test an analytic axiom.
"""

from itertools import combinations, permutations, product
from math import factorial


def partitions(positions, width):
    """Visit equal-sized partitions once by fixing the least remaining element."""
    if not positions:
        yield ()
        return
    first = min(positions)
    for extra in combinations(sorted(positions - {first}), width - 1):
        block = frozenset((first,) + extra)
        for tail in partitions(positions - block, width):
            yield (block,) + tail


def test_exchanges(size, width):
    total = tests = 0
    for partition in partitions(frozenset(range(size)), width):
        total += 1
        for x, y in combinations(range(size), 2):
            swap = {x: y, y: x}
            image = {frozenset(swap.get(z, z) for z in block) for block in partition}
            together = any({x, y} <= block for block in partition)
            assert (image == set(partition)) == together
            tests += 1
    assert total == factorial(size) // (factorial(width) ** (size // width) * factorial(size // width))
    print(f"N={size}, W={width}: {total} partitions and {tests} exchanges passed")


def test_enumerations(size, width):
    """Check the three threshold relations for one representative partition."""
    q = [x // width for x in range(size)]
    total = 0
    for choices in product(permutations(range(width)), repeat=size // width):
        labels = sum(choices, ())
        total += 1
        assert len(set(zip(labels, q))) == size
        for x, y in product(range(size), repeat=2):
            for a, expected in ((-1, x == y), (0, q[x] == q[y]), (1, True)):
                relation = all(v[x] == v[y] for v, c in ((labels, -1), (q, 0)) if a <= c)
                assert relation == expected
    assert total == factorial(width) ** (size // width)
    print(f"N={size}, W={width}: all {total} within-class enumerations passed")


def test_towers(n):
    """Each binary tree gives a distinct list of class partitions."""
    leaves = list(range(2**n))
    trees = set()
    for label_order in permutations(leaves):
        levels = []
        for t in range(n + 1):
            w = 2**t
            levels.append(frozenset(frozenset(label_order[i:i+w]) for i in range(0, 2**n, w)))
        for lower, upper in zip(levels, levels[1:]):
            assert all(sum(b <= a for b in lower) == 2 for a in upper)
        trees.add(tuple(levels))
    # The two children at each internal vertex can be interchanged.
    assert len(trees) * (2 ** (2**n - 1)) == factorial(2**n)
    print(f"n={n}: {len(trees)} distinct nested binary partitions checked")


def test_digits(p, bound):
    cases = 0
    for n in range(1, bound+1):
        for digits in product(range(p), repeat=n):
            # Read the tuple in increasing order of powers, as polynomial coefficients.
            def encode(d):
                return sum(v * p**i for i, v in enumerate(d))
            x = encode(digits)
            for t in range(n+1):
                assert divmod(x, p**t) == (encode(digits[t:]), encode(digits[:t]))
                cases += 1
        if n >= 2:
            # Add p copies of the unit, with and without carrying.
            assert sum([1]*p) % p**n != 0
            one = (1,) + (0,)*(n-1)
            assert tuple(p*c % p for c in one) == (0,)*n
    print(f"base {p}: {cases} digit splits through length {bound} passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable all assertions")
    for size, width in ((4, 2), (8, 2), (8, 4)):
        test_exchanges(size, width)
        test_enumerations(size, width)
    for n in (2, 3):
        test_towers(n)
    for p in (2, 3, 5):
        test_digits(p, 4)
