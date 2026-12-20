"""Check Addendum 171 §171.3 at a fixed origin. Python 3, no dependencies.

Start with agreement pattern 0. A, B, C, D reverse one relative color.
Reversing E complements all four comparisons. Each named mark changes
three times. Distinctness is tested before the fifteenth change.
"""
from collections import Counter
from fractions import Fraction

changes = (1, 2, 4, 8, 15)
missing = Counter()


def enumerate_passages(current, left, seen):
    for j, count in enumerate(left):
        if count == 0:
            continue
        new = current ^ changes[j]
        if len(seen) == 15:
            assert sum(left) == 1 and new == 0
            (omitted,) = set(range(16)) - seen
            # Re-centering on a visited pattern x changes the absent pattern
            # to omitted XOR x. Each nonzero value occurs exactly once.
            assert {omitted ^ x for x in seen} == set(range(1, 16))
            missing[omitted] += 1
        elif new not in seen:
            rest = list(left)
            rest[j] -= 1
            enumerate_passages(new, rest, seen | {new})


if __name__ == "__main__":
    enumerate_passages(0, [3] * 5, {0})
    n = sum(missing.values())
    assert n == 4320 and missing == Counter({q: 288 for q in range(1, 16)})
    print("Passages", n, "  Misses per nonzero pattern", missing[1])
    for q in range(1, 16):
        hits = n - missing[q]
        for name, w_hit, w_miss, expected in [
            ("A", 2, 2, Fraction(14, 15)), ("B", 1, 16, Fraction(7, 15))
        ]:
            v0 = hits*w_hit + missing[q]*w_miss
            vq = hits*w_hit
            assert v0 == 8640 and Fraction(vq, v0) == expected
            if q == 1:
                print(name, " visits to 0 and q", v0, vq, " ratio", expected)
