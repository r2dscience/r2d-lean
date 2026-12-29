"""Finite examples for Addenda 245 and 246. Python standard library, exact integers."""
from collections import Counter
from itertools import product
from math import comb, lcm, prod

if not __debug__:
    raise RuntimeError("Run without -O, so all checks are enabled.")


def section(p, coefficients):
    return coefficients[p - 1::p]


def record(n, tests):
    return tuple(tuple(comb(n, k) % p for k in range(p**d)) for p, d in tests)


def dials(position, last=6):
    return tuple(position % d for d in range(1, last + 1))


# Count the five fibres of the elementary example on the first page.
roots = [sum((y*y - x**3 + x) % 5 == 0 for y in range(5)) for x in range(5)]
assert roots == [1, 1, 2, 2, 1]
points = sum(roots) + 1
assert 6 - points == -2
print("245.2 | Curve modulo 5: 7 affine points, 1 at infinity, a_5 = -2.")

# Enumerate arrangements independently of Pascal's recurrence.
for n in range(14):
    counts = Counter(sum(bits) for bits in product((0, 1), repeat=n))
    assert [counts[k] for k in range(n+1)] == [comb(n, k) for k in range(n+1)]
    if n == 5:
        assert [counts[k] for k in range(n+1)] == [1, 5, 10, 10, 5, 1]
    for k in range(n):
        assert (n-k)*counts[k] == (k+1)*counts[k+1]
print("245.9 | Five motors: 1, 5, 10, 10, 5, 1. Binding-step identity checked for N <= 13.")

for p in (2, 3, 5, 7, 11, 13):
    assert all(comb(p, i) % p == 0 for i in range(1, p))
    for n in range(81):
        for k in range(n+2):
            assert (comb(n, k) - comb(n//p, k//p)*comb(n % p, k % p)) % p == 0
        for j in range(4):
            assert comb(n, p**j) % p == n//p**j % p
assert comb(6, 2) % 6 == 3
assert comb(13, 5) == 1287 and comb(13, 5) % 5 == 2
print("245.10 | Frobenius and Lucas checks at six primes. C(6,2) mod 6 = 3.")

for p in range(1, 11):
    for length in range(51):
        a = [(-1)**i * (3*i+2) for i in range(length)]
        block = [c for c in a for _ in range(p)]
        assert section(p, block) == a
        assert section(p, [1]*length) == [1]*(length//p)
        for b in range(1, 11):
            assert section(b, section(p, a)) == section(p*b, a)
        if p > 1:
            phi = [c if i == 0 else 0 for c in a for i in range(p)]
            assert not any(section(p, phi))
assert section(5, list(range(13))) == [4, 9]
print("245.11 | Endpoint section, retraction and composition for block lengths 1 to 10.")

assert record(13, [(5, 2)]) == record(38, [(5, 2)])
differences = [k for k in range(39) if (comb(13, k) - comb(38, k)) % 5]
assert min(differences) == 25
assert [[comb(n, k) % 5 for k in (1, 5, 25)] for n in (13,38)] == [[3,2,0], [3,2,1]]
print("246.2 | N = 13 and 38 agree through degree 24 modulo 5 and differ at degree 25.")

for tests in ([], [(2,0)], [(5,2)], [(2,1),(2,2),(3,1),(5,1)], [(2,2),(3,2),(2,2),(7,0)]):
    L = lcm(*(p**d for p, d in tests))
    # The smallest divisor > 1 is prime, even for an empty test list.
    value = L * prod(p for p, d in tests) + 1
    q = next(i for i in range(2, value+1) if value % i == 0)
    assert L % q and all(q != p for p, d in tests)
    records = [record(n, tests) for n in range(L)]
    assert len(set(records)) == L
    for n in range(841):
        assert record(n, tests) == records[n % L] == record(n+L, tests)
        assert comb(n, 1) % q != comb(n+L, 1) % q
print("246.3 | Verified five lists, including repeats, depth zero and the empty list, on 0..840.")

for start in (0, 1):
    a = start
    for depth in range(100):
        assert a == (start + depth) % 2
        a = 1-a
    assert a == start
print("246.4 | Both renewal labels alternate at every step and return in two.")

assert lcm(*range(1,7)) == 60 and lcm(*range(1,8)) == 420
assert len({dials(u) for u in range(420)}) == 60
assert len({dials(u, 7) for u in range(420)}) == 420
assert [u % 7 for u in range(0,420,60)] == [0,4,1,5,2,6,3]
for u in range(420):
    assert [v for v in range(420) if dials(v) == dials(u)] == [u % 60 + 60*j for j in range(7)]
    for t in range(420):
        assert ((u+t) % 420) % 60 == (u % 60 + t) % 60
        assert dials((u+t) % 420) == dials((u % 60+t) % 60)
assert ((60 % 60) % 7, (60 % 420) % 7) == (0,4)
print("246.5 | 420 starting positions x 420 elapsed counts. Seventh dial at returns: 0,4,1,5,2,6,3.")

# At one fixed internal record, examine all binary references on the three worlds.
for terminal, larger0, larger1 in product((0, 1), repeat=3):
    pairs = [(terminal, True), (larger0, False), (larger1, False)]
    decodes = all(r != s or a == b for r, a in pairs for s, b in pairs)
    assert decodes == (terminal != larger0 and terminal != larger1)
print("246.6 | All eight binary reference assignments checked at a fixed report.")
