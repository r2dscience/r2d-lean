"""Independent finite checks of Addendum 242. Python 3.10+ with no external packages."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm

def calibrated():
    # Start at arbitrary offsets and levels, using the same unit within a history.
    forward, backward = {}, {}
    cases = matched = 0
    for N, L, a, b in product(range(1,9), range(1,9), range(1,6), range(1,6)):
        u = F(2*N+1,3*L+2)
        def H(k): return F(-N,11) + k * N * u
        def P(k): return F(L,7) + k * L * u
        i, j = N+b, L+a
        dh, dl = H(i+1)-H(i), P(j+1)-P(j)
        gh, gl = H(i+a)-H(i), P(j+b)-P(j)
        rate, steps, R = F(N,L), F(a,b), gh/gl
        assert dh/dl == rate and R == steps * rate
        assert forward.setdefault((R,rate),steps) == steps
        assert backward.setdefault((R,steps),rate) == rate
        if a == b:
            assert R == rate
            matched += 1
        cases += 1
    # At zero enclosing frequency, positive step ratios cannot be inferred.
    assert F(0,4)*F(2,1) == F(0,4)*F(1,1)
    print(f'242.1–2  {cases} calibrated comparisons including {matched} matched step counts. Zero case checked.')

def passages():
    direct = [u//2 for u in range(8)]
    first = [u//4 for u in range(8)]
    second = [[2*x+v//4 for v in range(8)] for x in range(2)]
    staged = [second[x][v] for x in first for v in range(8)]
    assert Counter(direct) == {y:2 for y in range(4)}
    assert Counter(first) == {0:4,1:4}
    assert Counter(second[0]+second[1]) == {y:4 for y in range(4)}
    assert Counter(staged) == {y:16 for y in range(4)}
    old, new = defaultdict(set), defaultdict(set)
    for n,a,marks in [(1,2,direct),(2,1,staged)]:
        trace = tuple((r*n*a,r*4) for r in range(257))
        assert [t[0] for t in trace[:5]] == [0,2,4,6,8]
        for y in marks:
            q = (1,4,4,y,trace)
            old[q].add(F(n,4))
            new[(q,n)].add(F(n,4))
    assert len(old) == 4 and all(v == {F(1,4), F(1,2)} for v in old.values())
    assert len(new) == 8 and all(len(v) == 1 for v in new.values())
    print('242.3    Four shared final marks. Identical tests 0 through 256. One elementary reading separates all four pairs.')

def bounds():
    # Enumerate the allowed products explicitly before testing the threshold.
    cases = 0
    for n,k,B in product(range(1,19),range(1,19),range(1,17)):
        left = {n*m for m in range(1,B+1)}
        right = {k*m for m in range(1,B+1)}
        common = left.intersection(right)
        g = gcd(n,k)
        assert bool(common) == (max(n//g,k//g) <= B)
        if common: assert min(common) == lcm(n,k) == n*k//g
        cases += 1
    # All restrictions on the nine pairs (count, occupation) in {1,2,3}².
    pairs = list(product(range(1,4),repeat=2))
    for mask in range(1 << len(pairs)):
        selected = [(n,m) for i,(n,m) in enumerate(pairs) if (mask>>i)&1]
        records, levels = defaultdict(set), defaultdict(set)
        for n,m in selected:
            records[n*m].add(n)
            levels[n].add(n*m)
        separates = all(len(ns)==1 for ns in records.values())
        disjoint = all(levels[n].isdisjoint(levels[k]) for n in levels for k in levels if n!=k)
        assert separates == disjoint
    print(f'242.4–5  512 occupation restrictions and {cases} bounded overlap comparisons.')

def divisors():
    table = defaultdict(set)
    for n in range(1,49):
        for a,c in product(range(1,48//n+1), repeat=2):
            table[n*a,n*c].add((n,a,c))
    for x,y in product(range(1,49),repeat=2):
        triplets = table[x,y]
        g = gcd(x,y)
        assert {n for n,a,c in triplets} == {n for n in range(1,g+1) if g%n==0}
        assert {n for n,a,c in triplets if gcd(a,c)==1} == {g}
    assert table[4,6] == {(1,4,6),(2,2,3)}
    print(f'242.6    {len(table)} positive reading pairs. For 4 and 6 the only coprime step counts are 2 and 3.')

def joint():
    # Work in units of ln 2. These are algebraic tests of D=N*g with log2 p=3.
    cases = nonzero = 0
    index = defaultdict(set)
    for N,L,a,b,v in product(range(1,7),range(1,7),range(1,5),range(1,5),range(1,5)):
        gain = 3-v
        D = N*gain
        R = F(N*a,L*b)
        assert D/(L*R) == F(b*gain,a)
        index[L,D,R].add((F(N,L),F(a,b),v))
        cases += 1
        nonzero += int(D != 0)
    for (_,D,_),opts in index.items():
        if D == 0: continue
        for x,y in product(opts,repeat=2):
            assert (x[0]==y[0]) == (x[1]==y[1]) == (x[2]==y[2])
    opt = index[4,2,F(1,2)]
    assert (F(1,4),F(2),1) in opt and (F(1,2),F(1),2) in opt
    assert F(2,4)/F(1,2) == 1
    print(f'242.7    {cases} joint readings in units of ln 2 including {nonzero} with nonzero area change. Common value for A and B is ln 2.')

if __name__ == '__main__':
    if not __debug__: raise SystemExit('Run with assertions enabled.')
    calibrated()
    passages()
    bounds()
    divisors()
    joint()
    print('PASS. All finite checks use exact arithmetic.')
