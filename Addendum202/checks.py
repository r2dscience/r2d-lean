"""Independent tests of common-background continuations and receiving counts."""
from collections import Counter
from math import comb, log1p, pi, isclose
from bisect import bisect_right
from itertools import product
from fractions import Fraction


def symmetric_set(b, d):
    s = {0}
    if d % 2 == 0:
        s.add(b // 2)
    for i in range(1, (d - len(s)) // 2 + 1):
        s.update((i, b - i))
    assert len(s) == d and all((-i) % b in s for i in s)
    return s


pairs_checked = 0
for m in range(2, 65):
    b = 2*m+2
    for d in (m, m+1):
        D = symmetric_set(b, d)
        pairs = {(u, (u+t) % b) for u in range(b) for t in D}
        assert len(pairs) == b*d
        assert all((u,u) in pairs for u in range(b))
        assert all((v,u) in pairs and ((u+1)%b, (v+1)%b) in pairs for u,v in pairs)
        assert set(Counter(u for u,v in pairs).values()) == {d}
        assert set(Counter(v for u,v in pairs).values()) == {d}
        pairs_checked += len(pairs)
    a, r = comb(2*m,m), comb(2*m,m+1)
    assert Fraction(a*b*(m+1), r*b*m) == Fraction(m+1,m)**2
    assert Fraction(a, r) == Fraction(m+1,m)

print(f"PASS: {pairs_checked:,} explicit compatible cyclic pairs (m=2..64), both symmetries, all diagonals, equal marginal support within each domain, and 63 exact squared ratios.")

# Shared continuation for entire joint assignments, but excesses differ and
# may be correlated across all native coordinates.
cases = 0
for a,b,T in product(range(1,5), range(1,5), range(1,5)):
    for n in range(T+1):
        X = set(product(*([range(a)]*n+[range(b)]*(T-n))))
        Y = set(product(*([range(b)]*T)))
        C = {(x, c) for x in X for c in range(4)
             if c == 0 or (sum(x)+c+sum(x[i]*x[i+1] for i in range(T-1))) % 3 == 0}
        D = {(x, c) for x in Y for c in range(4)
             if c == 0 or (sum(x)*c) % 2 == 0}
        assert all((x,0) in C for x in X)
        assert all((x,0) in D for x in Y)
        Q1, Q2 = {x for x,c in C}, {x for x,c in D}
        assert Q1 == X and Q2 == Y
        assert Fraction(len(Q1),len(Q2)) == Fraction(a,b)**n
        cases += 1
print(f"PASS: {cases} explicit common-section joint-domain cases, arbitrary correlated extensions, exact receiving ratio.")
# All possible finite relations on two native identities and three reference marks.
# 2^6 relations; all sixteen with the fixed common section give both receivers.
pairs = list(product(range(2),range(3)))
covered = sections = 0
for mask in range(1 << len(pairs)):
    C = {v for i,v in enumerate(pairs) if mask >> i & 1}
    has_section = all((x,0) in C for x in range(2))
    image = {x for x,c in C}
    if has_section:
        assert image == {0,1}
        sections += 1
    if image == {0,1}:
        covered += 1
assert sections == 16 and covered == 49
print("PASS: all 64 two-by-three relations; 16 fixed common sections; 49 full receiving images (section sufficient, not necessary).")

print("\nm         N_m(1)   native log   excess d=m   excess d=m^2")
for m in [64,256,4096,65536,262144]:
    q=[0.]
    for k in range(1,m+1):
        z=q[-1]+log1p((2*k-1)/(m-k+1))
        if z > 1: break
        q.append(z)
    n=sum((1 if i==0 else 2)*(2*bisect_right(q,1-z)-1) for i,z in enumerate(q))
    native=n*log1p(1/m)
    small=n*log1p(1/(m*m))
    assert abs(native-pi) < 1.5/(m**0.5)
    assert small <= n/(m*m)
    print(f"{m:>6} {n:>13} {native:>13.9f} {native:>13.9f} {small:>14.9f}")
print("PASS: native admission and logarithmic suppression checks (floating-point deficits). Limits are analytic, not numerical proofs.")
