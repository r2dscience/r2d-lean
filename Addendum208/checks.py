"""Exact finite tests for R²D 208, Multiplicity Before Gravitational Area.

Run with Python 3.9+ and no third-party dependencies.
All admissions use integer comparisons. Floats are only for printing limits.
"""
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import comb, gcd, log1p, pi, prod


def weights(m, u):
    """Common rescaling of binom(2m, m+k) for 0 <= k <= u, without 4**m."""
    assert 0 <= u <= m
    w = [prod(range(m + 1, m + u + 1))]
    for k in range(1, u + 1):
        value, remainder = divmod(w[-1] * (m - k + 1), m + k)
        assert remainder == 0
        w.append(value)
    divisor = reduce(gcd, w)
    return [v // divisor for v in w]


def below(w, u):
    """Number of signed triples with Q < q(u). Symmetry in x,y halves the loop."""
    if u == 0:
        return 0
    threshold = w[0] ** 2 * w[u]
    total = 0
    for x in range(u):
        bound = threshold // w[x]
        z = u - 1
        for y in range(x, u):
            while z >= 0 and w[y] * w[z] <= bound:
                z -= 1
            if z < 0:
                break
            xy = (1 if x == 0 else 2) * (1 if y == 0 else 2)
            total += xy * (1 if x == y else 2) * (2 * z + 1)
    return total


def projected(w, j):
    """Number of signed pairs with Q2 <= q(j), including the outer boundary."""
    threshold = w[0] * w[j]
    y = j
    size = 0
    for x in range(j + 1):
        while w[x] * w[y] < threshold:
            y -= 1
        size += (1 if x == 0 else 2) * (2 * y + 1)
    return size


def explicit_layer(m, j):
    """Independent binomial test. Used for small m only."""
    b = [comb(2*m, m+k) for k in range(m + 1)]
    lo, hi = b[0] ** 2 * b[j+1], b[0] ** 2 * b[j]
    return [xyz for xyz in product(range(-j, j+1), repeat=3)
            if lo < prod(b[abs(k)] for k in xyz) <= hi]


def test_small():
    for m in range(1, 14):
        w = weights(m, m)
        b = [comb(2*m, m+k) for k in range(m + 1)]
        for j in range(m):
            layer = explicit_layer(m, j)
            assert (j, 0, 0) in layer
            assert len(layer) == below(w, j+1) - below(w, j)
            disk = sum(b[abs(x)] * b[abs(y)] >= b[0]*b[j]
                       for x, y in product(range(-j, j+1), repeat=2))
            assert projected(w, j) == disk
    print("All 91 small layers and projected disks agree with direct enumeration.")


def sign(x):
    assert x != 0
    return 1 if x > 0 else -1


def pair(a, b):
    value = sum(x*y for x, y in zip(a, b))
    if value:
        return sign(value)
    # Antipodally odd finite tie rule. Orthogonal pairs are null in the continuum.
    return sign(next(x for x in a if x)) * sign(next(y for y in b if y))


def test_shells():
    # Use the six axial labels of a real binomial layer for explicit enumeration.
    X = [t for t in explicit_layer(2, 1) if sum(map(abs, t)) == 1]
    assert len(X) == 6
    n = len(X)
    assert all(pair(a, b) == -pair(tuple(-v for v in a), b)
               for a, b in product(X, repeat=2))
    A, B = [], []
    for xyz in product(X, repeat=6):
        p, q, r = (pair(xyz[i], xyz[i+1]) for i in (0, 2, 4))
        if p*q*r == 1:
            A.append(xyz)
        if p*r == 1:
            B.append(xyz)
    assert len(A) == len(B) == n**6 // 2
    for k in (1, 2, 3):
        for indices in combinations(range(6), k):
            counts = [Counter(tuple(t[i] for i in indices) for t in domain)
                      for domain in (A, B)]
            assert counts[0] == counts[1]
            assert set(counts[0].values()) == {n**(6-k) // 2}
    for name, domain, expected in (("A", A, [3]*6), ("B", B, [3,3,6,6,3,3])):
        W = [len({t[:i] + t[i+1:] for t in domain}) for i in range(6)]
        K = [Fraction(len(domain), w) for w in W]
        assert K == expected
        assert {k*Fraction(w, sum(W)) for k, w in zip(K, W)} == {Fraction(len(domain),sum(W))}
        print(name, "full count", len(domain), "K_cut/K_shell", [str(k/n) for k in K])
    # Different genuine layer sizes. Product completion gives equality at every cut.
    Xs = [explicit_layer(8, j) for j in (1, 2, 3)]
    omega = list(product(*Xs))
    for i, layer in enumerate(Xs):
        W = len({t[:i]+t[i+1:] for t in omega})
        assert len(omega) == W * len(layer)
    print("Product completion verified at layer sizes", list(map(len, Xs)))


def test_redistribution():
    # Divide E(s) by 4*pi throughout. The accumulated defect then uses denominator 2*s.
    for f in (lambda s: Fraction(3, 5), lambda s: 1 - Fraction(1, 2+s)):
        def scaled(s):
            return s * f(s)
        for s in range(1, 21):
            total = Fraction(0)
            for step in range(10):
                t = (2**step)*s
                defect = scaled(2*t) - 2*scaled(t)
                assert (defect == 0) == (f(1) == f(2))
                total += defect / (2*t)
                assert total == f(2*t) - f(s)
    print("Exact doubling and accumulated-error checks passed.")


def table():
    print("\nAt q_m(j) approaching 1, compare the native shell and four times the native log ratio.")
    print("      m      j     K_shell    K_shell/m    4 N_m log(1+1/m)     K_band/m   K(2j)/K(j)")
    for j, half_width in zip((8, 16, 32, 64, 128, 256), (2, 3, 5, 8, 12, 20)):
        m = j*j
        w = weights(m, 2*j+1)
        K = below(w, j+1) - below(w, j)
        K2 = below(w, 2*j+1) - below(w, 2*j)
        band = Fraction(below(w, j+half_width) - below(w, j-half_width), 2*half_width)
        N = projected(w, j)
        print(f"{m:7} {j:6} {K:11} {K/m:12.7f} {4*N*log1p(1/m):19.7f}"
              f" {float(band/m):12.7f} {K2/K:12.7f}")
    print("Target for the three area columns", 4*pi, "and for the final ratio", 4)


if __name__ == "__main__":
    test_small()
    test_shells()
    test_redistribution()
    table()
