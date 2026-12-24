"""Exact finite checks for Addendum 195. Python 3.9+, stdlib."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd


def check_clocks():
    npairs = nfaces = nroles = 0
    for K in range(3, 65):
        ticks = range(K)
        fibers = defaultdict(set)
        for a, b in product(ticks, repeat=2):
            tests = tuple(j for j in ticks if (a + j) % K == b)
            assert tests == ((b - a) % K,)
            fibers[tests[0]].add((a, b))
            npairs += 1
        assert len(fibers) == K
        for d, pairs in fibers.items():
            a, b = min(pairs)
            assert pairs == {((a+s) % K, (b+s) % K) for s in ticks}
            assert len(pairs) == K
        if K % 2 == 0:
            assert len({d % 2 for d in fibers}) == 2
            assert len({(b-a) % 2 for a, b in product(ticks, repeat=2)}) == 2
            u = K//2
            assert (u, (u+u) % K) == (u, 0)
            assert all((v+u) % K != v for v in ticks)

        # Split along simultaneous advance. Use lifted coordinates for edge
        # lengths and reduce endpoints modulo K only when counting incidence.
        edges = Counter()
        faces = set()
        for a, b in product(ticks, repeat=2):
            p, q, r, s = (a,b), (a+1,b), (a,b+1), (a+1,b+1)
            for f in ((p,q,s),(p,r,s)):
                for col in zip(*((i,j,j-i) for i,j in f)):
                    assert max(col) - min(col) == 1
                verts = tuple(sorted((i % K,j % K) for i,j in f))
                assert len(set(verts)) == 3
                faces.add(verts)
                edges.update(combinations(verts,2))
        assert (len(edges),len(faces)) == (3*K*K,2*K*K)
        assert set(edges.values()) == {2}
        nfaces += len(faces)
        loop = [(0,d % K) for d in range(K+1)]
        assert sum((t[1]-s[1]) % K for s,t in zip(loop,loop[1:])) == K
        assert all((K+1)*j % K == j for j in ticks)
    print(f'PASS  K = 3..64. {npairs:,} pairs, {nfaces:,} triangles, exact profiles,')
    print('      edge incidence, one-step winding, endpoint sampling ambiguity.')

    for K in range(2,9):
        for n in range(1,6):
            tables = Counter()
            for marks in product(range(K), repeat=n):
                tab = tuple(tuple((b-a) % K for b in marks) for a in marks)
                assert tab == tuple(tuple((b-a) % K for b in tab[0]) for a in tab[0])
                tables[tab] += 1
                nroles += 1
            assert len(tables) == K**(n-1) and set(tables.values()) == {K}
    print(f'PASS  K = 2..8, 1..5 roles. {nroles:,} marked profiles and their tables.')


def check_faithfulness():
    count = 0
    for k in range(-64,65):
        survived = []
        for K in range(2,65):
            good = len({(k*j) % K for j in range(K)}) == K
            assert good == (gcd(k,K)==1)
            survived.append(good)
            count += 1
        assert all(survived) == (abs(k)==1)
    assert all(len({3*j % K for j in range(K)}) == K for K in (2,4,8,16,32,64))
    print(f'PASS  {count:,} tests of integer transport on finite clocks.')
    print('      k = 3 survives every tested power of two and fails at K = 3.')


def roots(k, x):
    # Circle values are exact fractions of one turn, reduced modulo 1.
    return sorted(((x+i)/k) % 1 for i in range(abs(k)))


def check_degrees():
    cases = transports = 0
    feasible = defaultdict(set)
    for k in range(-8,9):
        for r in range(1,13):
            solutions = [m for m in range(-12,13) if k*m == r]
            # All solutions of k*m=r here have |m| <= 12.
            assert bool(solutions) == (k != 0 and r % abs(k) == 0)
            cases += 1
            if not solutions:
                continue
            feasible[r].add(k)
            copies = r//abs(k)
            for i, j in product(range(11),range(13)):
                d, x = Q(i,11), Q(j,13)
                y = (k*d+x) % 1
                A, B = roots(k,x)*copies, roots(k,y)*copies
                assert len(A) == len(B) == r and len(set(A)) == abs(k)
                assert all((k*a) % 1 == x for a in A)
                assert sorted((a+d) % 1 for a in A) == sorted(B)
                assert (sum(B) - sum(A) - r*d) % 1 == 0
                transports += 1
            # One full turn permutes the roots, with unchanged total set.
            assert roots(k,Q(0)) == roots(k,Q(1))
    for p, q in combinations(range(1,13),2):
        if gcd(p,q)==1:
            assert feasible[p] & feasible[q] == {-1,1}
    assert feasible[2] & feasible[4] == {-2,-1,1,2}
    print(f'PASS  {cases} degree equations, {transports:,} exact transports of root multisets.')
    for p, q in ((2,3),(2,4),(6,9)):
        print(f'      sizes {p} and {q} admit k in {sorted(feasible[p] & feasible[q])}.')



def regular(r, m, x):
    """Formula (195.13), with exact values in turns."""
    return sorted(((m*x+i)/r) % 1 for i in range(r))


def check_relative():
    eqs = certs = pairings = 0
    for k, ell in product(range(-6, 7), repeat=2):
        possible = []
        for r in range(1, 13):
            # For k != 0 any solution is in [-72,72]. For k=0, m=0 is enough.
            L = r*ell
            eqs += 1
            solutions = [m for m in range(-72, 73) if k*m == L]
            predicted = (ell == 0) if k == 0 else (L % k == 0)
            assert bool(solutions) == predicted
            if not solutions:
                continue
            possible.append(r)
            m = 0 if k == 0 else solutions[0]
            for x in (Q(0), Q(1,4), Q(-1,7), Q(4,3)):
                A = regular(r,m,x)
                assert len(A) == len(set(A)) == r
                assert regular(r,m,x+1) == A
                for d in (Q(0), Q(1,3), Q(5,8), Q(-2,5)):
                    B = regular(r,m,x+k*d)
                    assert sorted((a+ell*d) % 1 for a in A) == B
                    assert (sum(B)-sum(A)-L*d) % 1 == 0
                    certs += 1
        if k:
            D = abs(k)//gcd(k,ell)
            assert possible == list(range(D,13,D))
        else:
            assert possible == ([] if ell else list(range(1,13)))
        for r,s in combinations(range(1,13),2):
            if gcd(r,s) == 1:
                assert (r in possible and s in possible) == (ell == 0 if k == 0 else ell % k == 0)
                pairings += 1
    print(f'PASS  {eqs:,} signed degree equations, {certs:,} distinct-set transports,')
    print(f'      {pairings:,} coprime pairs of sizes for the two-transition criterion.')


def check_recursion():
    def least(k,l):
        return abs(k)//gcd(k,l)
    triplets = strict = 0
    for k,ell,j in product(range(-8,9),repeat=3):
        if not k or not ell:
            continue
        direct = least(k,j)
        stepwise = least(k,ell)*least(ell,j)
        assert stepwise % direct == 0
        strict += stepwise > direct
        triplets += 1
    for x in (Q(0),Q(1,2)):
        marks = regular(2,1,x)
        assert [2*v % 1 for v in marks] == [x,x]
    assert (least(2,2),least(2,1)*least(1,2)) == (1,2)
    pairs = list(product(range(4),repeat=2))
    new = [(x,y) for x,y in product(pairs,repeat=2)
           if x != y and (x[1]-x[0])%4 == (y[1]-y[0])%4]
    assert len(new) == 48
    print(f'PASS  {triplets:,} direct and two-stage comparisons ({strict:,} strict),')
    print('      round-trip duplicates and 48 ordered substitutions on the four-position clock.')



if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    check_clocks()
    check_faithfulness()
    check_degrees()
    check_relative()
    check_recursion()
    print('All finite checks passed. See the proof guide for the continuous arguments.')
