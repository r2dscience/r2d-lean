#!/usr/bin/env python3
"""Independent finite checks for Addendum 259. Run with Python 3, no packages."""
from collections import Counter
from itertools import combinations, product

SIGNS = (1, -1)
STATES = tuple(product(SIGNS, repeat=2))  # A, B, C, D
ROW, COL = zip(*STATES)
DIAG = tuple(u * v for u, v in STATES)
READINGS = (ROW, COL, DIAG)
POSITIONS = range(4)
DEGREE = 32


def pairing(q):
    """A partition ignores any simultaneous renaming of the two classes."""
    return frozenset(frozenset(i for i in POSITIONS if q[i] == s) for s in SIGNS)


def orbit(start, step):
    for _ in range(DEGREE + 1):
        yield start
        start = step[start]


def check_readings():
    balanced = [q for q in product(SIGNS, repeat=4) if sum(q) == 0]
    assert len(balanced) == 6
    assert {pairing(q) for q in balanced} == {pairing(q) for q in READINGS}
    for q, r in combinations(READINGS, 2):
        assert all(len(a & b) == 1 for a in pairing(q) for b in pairing(r))

    # Enumerate all functions, including those that are not permutations.
    allowed = [f for f in product(POSITIONS, repeat=4)
               if all(f[i] != i and ROW[f[i]] == ROW[i] for i in POSITIONS)]
    assert allowed == [(1, 0, 3, 2)]
    step = allowed[0]
    for q in READINGS:
        assert pairing(tuple(q[i] for i in step)) == pairing(q)
        for x, y in combinations(POSITIONS, 2):
            moved = list(q)
            moved[x], moved[y] = moved[y], moved[x]
            assert (pairing(moved) == pairing(q)) == (q[x] == q[y])
    print("Three balanced partitions, one allowed map among 256, 18 single-swap tests passed.")

    for length in range(1, DEGREE + 2):
        laws = []
        for q in READINGS:
            law = Counter(tuple(q[j] for j in orbit(i, step))[:length] for i in POSITIONS)
            assert sorted(law.values()) == [2, 2]
            laws.append(law)
        assert laws[1] == laws[2]
        assert (laws[0] == laws[1]) == (length == 1)
    print(f"Column and agreement have identical record counts for lengths 1 through {DEGREE + 1}.")
    return step


def mul(x, y):
    """Multiply a + b*w and c + d*w in F_7[w]/(w^2 - 3)."""
    (a, b), (c, d) = x, y
    return (a*c + 3*b*d) % 7, (a*d + b*c) % 7


def seventh(x):
    y = (1, 0)
    for _ in range(7):
        y = mul(y, x)
    return y


def check_field(step):
    field = tuple(product(range(7), repeat=2))
    assert all(seventh((a, b)) == (a, -b % 7) for a, b in field)
    roots = [[x for x in field if mul(x, x) == (d, 0)] for d in (2, 3)]
    encoded = [((3*u % 7, 0), (0, v % 7)) for u, v in STATES]
    assert list(product(*roots)) == encoded
    for i, (x, y) in enumerate(encoded):
        assert (seventh(x), seventh(y)) == encoded[step[i]]
    print("Seventh powers checked on all 49 elements and all four ordered root pairs.")


def characters(n):
    chi8 = {1: 1, 7: 1, 3: -1, 5: -1}.get(n % 8, 0)
    chi12 = {1: 1, 11: 1, 5: -1, 7: -1}.get(n % 12, 0)
    return chi8, chi12, chi8 * chi12


def check_factors(step):
    for p, expected in [(7, (1, -1, -1)), (5, (-1, -1, 1))]:
        # The product character corresponds to the product of the two roots.
        traces = tuple(sum(x*x % p == d % p for x in range(p)) - 1 for d in (2, 3, 6))
        assert characters(p) == traces == expected
        series = zip(*(characters(p**n) for n in range(DEGREE + 1)))
        for q, w, coeff in zip(READINGS, traces, series):
            # Multiply by 1 - w*T, retaining degrees 0 through DEGREE.
            assert coeff[0] == 1
            assert all(a - w*b == 0 for a, b in zip(coeff[1:], coeff))
            if p == 7:
                assert coeff == tuple(q[i] for i in orbit(0, step))
        print(f"p = {p}, character values {traces}, local products checked through degree {DEGREE}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    update = check_readings()
    check_field(update)
    check_factors(update)
