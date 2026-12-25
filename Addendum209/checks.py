"""Finite checks for the R²D orbital replacement derivation. Python 3, no packages.

Run with python3 check_orbital_lift.py. The assertions below check exact finite
statements, not the continuous classification theorem or planetary dynamics.
"""
from collections import Counter
from itertools import product
from math import gcd


def require(test):
    if not test:
        raise AssertionError("An orbital comparison failed")


def labels(a, b, n):
    return (a + b) % n, (a - b) % n


def primitive_marks(n):
    # A product of independent choices of two n-place marks.
    pairs = list(product(range(n), repeat=2))
    table = Counter(labels(a, b, n) for a, b in pairs)
    k = gcd(2, n)
    require(set(table.values()) == {k} and len(table) * k == n*n)
    # Each separate mark has n distinct possible rows or columns, even when
    # the joint record loses the simultaneous half-turn.
    rows = {tuple(labels(a, b, n) for b in range(n)) for a in range(n)}
    cols = {tuple(labels(a, b, n) for a in range(n)) for b in range(n)}
    require(len(rows) == len(cols) == n)
    if n % 2 == 0:
        h = n//2
        for a, b in pairs:
            require(labels(a, b, n) == labels(a+h, b+h, n))
            require(labels(a, b, n) != labels(a+h, b, n))
            require(labels(a, b, n) != labels(a, b+h, n))
    return len(pairs)


def ordinary_grid(k):
    # Pull a k x k grid of (m,d) back to the 2k x 2k primitive grid.
    n = 2*k
    count = Counter()
    for a, b in product(range(n), repeat=2):
        if (a-b) % 2:
            continue
        m, d = ((a+b)//2) % k, ((a-b)//2) % k
        count[m, d] += 1
        require((a, b) in {((m+d+s) % n, (m-d+s) % n) for s in (0,k)})
        require((a % k, b % k) == ((m+d) % k, (m-d) % k))
        require(((a-b) % k) == ((2*d) % k))
        # Transport k steps of m, then k of d. Either lap alone exchanges sheets.
        lap_m = ((a+k) % n, (b+k) % n)
        lap_d = ((a+k) % n, (b-k) % n)
        require(lap_m == lap_d and lap_m != (a,b))
        require(((lap_m[0]+k) % n, (lap_m[1]-k) % n) == (a,b))
    require(len(count) == k*k and set(count.values()) == {2})
    require(len({2*d % k for d in range(k)}) == k//gcd(k, 2))
    return len(count)


def closed_comparisons(limit):
    # The collapsed integer turns are (1,-1) and (1,1).
    for p, q in product(range(-limit, limit+1), repeat=2):
        residue = (p+q) % 2
        u, v = (p-residue-q)//2, (p-residue+q)//2
        require((p,q) == (residue+u+v, -u+v))
        require((p-q) % 2 == residue)
    # Enumerate all additive residues with ordinary laps in Z/n.
    for n in range(2, limit+1):
        candidates = {(x,y) for x,y in product(range(n),repeat=2)
                      if (x-y) % n == (x+y) % n == 0}
        require(candidates == ({(0,0), (n//2,n//2)} if n%2 == 0 else {(0,0)}))


def exact_ellipse():
    # Unit circle parameter (c,s) given by integer triples with c²+s²=r².
    # A=3 and B=1 or -1. In units with semimajor axis 10, compare numerators
    # over r². This is exact even when r is very large.
    seen = 0
    for x,y in product(range(-12,13), repeat=2):
        if not (x or y):
            continue
        c, s, r = x*x-y*y, 2*x*y, x*x+y*y
        require(c*c+s*s == r*r)
        for b in (-1,1):
            u,v = (3+b)*c, (3-b)*s
            out = (u*u-v*v, 2*u*v)
            require(out == (10*(c*c-s*s)+6*b*r*r, 16*c*s))
            require(out == ((-u)**2-(-v)**2, 2*(-u)*(-v)))
            require((out[0]-6*b*r*r)**2*64 + out[1]**2*100 == 6400*r**4)
            seen += 1
    return seen


def main():
    p = sum(primitive_marks(n) for n in range(2,65))
    print(f"Independent mark pairs tested: {p:,} (resolutions 2 through 64).")
    k = sum(ordinary_grid(n) for n in range(2,65))
    print(f"Ordinary records tested: {k:,}. Each has exactly two lifts.")
    closed_comparisons(100)
    print("40,401 loop pairs reduced. Only zero or common order-two carry survives.")
    print(f"Exact ellipse evaluations: {exact_ellipse():,}. Separate squares lose the relative sign.")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
