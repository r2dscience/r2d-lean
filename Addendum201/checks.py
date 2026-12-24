#!/usr/bin/env python3
"""Exact finite tests for 'What does one enclosing count determine?'
Use Python 3.10 or later, standard library only. Run without -O.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product, permutations
from math import factorial, prod


def invert(g):
    """Return (integer matrix, denominator) for G inverse, or None if singular.
    Gram inputs are positive semidefinite, so no pivoting is needed.
    """
    n = len(g)
    a = [list(row) + [int(i == j) for j in range(n)] for i,row in enumerate(g)]
    prev = 1
    for k in range(n):
        pivot = a[k][k]
        if pivot == 0:
            return None
        assert pivot > 0
        r = a[k]
        for i in range(n):
            if i == k:
                continue
            x = a[i][k]
            a[i] = [(pivot*u - x*v)//prev for u,v in zip(a[i],r)]
        prev = pivot
    return [r[n:] for r in a], prev


def gram(family,n):
    # family maps projective binary words to their positive multiplicities
    return [[sum(w*x[i]*x[j] for x,w in family.items()) for j in range(n)]
            for i in range(n)]


def is_ring(edges,n):
    if len(edges) != n:
        return False
    adj = [set() for _ in range(n)]
    for i,j in edges:
        adj[i].add(j)
        adj[j].add(i)
    if any(len(row)!=2 for row in adj):
        return False
    visited, stack = {0}, [0]
    while stack:
        fresh = adj[stack.pop()] - visited
        stack.extend(fresh)
        visited.update(fresh)
    return len(visited)==n


def recover(inverse,n):
    if inverse is None:
        return None
    p,d = inverse
    if any(sum(abs(x) for x in row)!=2*row[i] for i,row in enumerate(p)):
        return None
    edges = {(i,j):(-1 if p[i][j]>0 else 1, Fraction(d,4*abs(p[i][j])))
             for i,j in combinations(range(n),2) if p[i][j]}
    if not is_ring(edges,n):
        return None
    assert prod(b for b,w in edges.values())==-1
    return edges


def missing_patterns(g):
    # Use only pair counts to read the four counts at every triple.
    for i,j,k in combinations(range(len(g)),3):
        counts4 = [g[i][i]+a*g[i][j]+b*g[i][k]+a*b*g[j][k]
                   for a,b in product((-1,1),repeat=2)]
        assert all(v>=0 and v%4==0 for v in counts4)
        if min(counts4)>0:
            return False
    return True


def strong_conflict(g):
    # Test simultaneous satisfiability of all pair targets at the 1-1/n threshold.
    if not g[0][0]:
        return False
    n = len(g)
    neighbors = [[] for _ in range(n)]
    for i,j in combinations(range(n),2):
        if abs(g[i][j])*n >= (n-2)*g[0][0]:
            b = 1 if g[i][j]>0 else -1
            neighbors[i].append((j,b))
            neighbors[j].append((i,b))
    known = {}
    for root in range(n):
        if root in known:
            continue
        known[root] = 1
        stack = [root]
        while stack:
            i = stack.pop()
            for j,b in neighbors[i]:
                val = known[i]*b
                if j in known and known[j]!=val:
                    return True
                if j not in known:
                    known[j] = val
                    stack.append(j)
    return False


def check_readout(family,edges):
    n = len(edges)
    positions = {}
    for x,w in family.items():
        e, = [e for e,(b,_) in edges.items() if x[e[0]]*x[e[1]]!=b]
        assert edges[e][1] == w
        positions[x] = set(e)
    assert len(set(map(frozenset,positions.values())))==n
    # Elementary differences via loss on deletion versus shared endpoint.
    for x,y in combinations(family,2):
        h = sum(u!=v for u,v in zip(x,y))
        assert (min(h,n-h)==1) == bool(positions[x]&positions[y])
    # Every longer difference decomposes along changes of the differing marks only.
    words = set(family) | {tuple(-v for v in x) for x in family}
    for x,y in combinations(words,2):
        diff = {i for i in range(n) if x[i]!=y[i]}
        intermediates = {z for z in words-{x,y}
                         if all(z[i]==x[i] for i in range(n) if i not in diff)}
        assert bool(intermediates) == (len(diff)>1)


def independent_families(n):
    # Generate from every order of elementary changes and every start.
    result = set()
    for order in permutations(range(n)):
        for start in product((-1,1), repeat=n-1):
            x = [1,*start]
            rows = set()
            for i in order:
                rows.add(tuple(v*x[0] for v in x))
                x[i] *= -1
            result.add(frozenset(rows))
    return result


def exhaustive(n):
    words = [(1,*x) for x in product((-1,1),repeat=n-1)]
    generated = independent_families(n)
    recovered = set()
    for mask in range(1<<len(words)):
        family = {row:1 for i,row in enumerate(words) if (mask>>i)&1}
        g = gram(family,n)
        inv = invert(g)
        edges = recover(inv,n)
        assert bool(edges)==(inv is not None and missing_patterns(g))
        assert bool(edges)==strong_conflict(g)
        if edges:
            check_readout(family,edges)
            recovered.add(frozenset(family))
    assert recovered==generated and len(recovered)==2**(n-2)*factorial(n-1)
    print(f'n={n}: {1<<len(words):,} supports tested, {len(recovered)} rings.')
    return len(recovered)


def weighted(n):
    # Construct signed targets and independently read them back.
    def words(target):
        for cut in range(n):
            x = [1]
            for i in range(n-1):
                x.append(x[-1]*target[i]*(-1 if i==cut else 1))
            yield tuple(x)
    targets = [(*b,-prod(b)) for b in product((-1,1),repeat=n-1)]
    weights = list(product((1,2,3), repeat=n)) if n<=5 else [tuple(range(1,n+1))]
    weights += [(2*n+3,)+(1,)*(n-1)]
    checked = 0
    for target in targets:
        for w in weights:
            family = dict(zip(words(target),w))
            g = gram(family,n)
            assert missing_patterns(g)
            assert strong_conflict(g)==(len(set(w))==1)
            result = recover(invert(g),n)
            expected = {tuple(sorted((i,(i+1)%n))):(target[i],w[i]) for i in range(n)}
            assert expected==result
            checked += 1
    print(f'n={n}: recovered {checked:,} weighted signed rings.')
    return checked


def histories(n):
    # Positions are cyclic gaps. A step from i to i+1 crosses mark i.
    total = 0
    for size in range(1,2*n+2):
        for directions in product((-1,1), repeat=size):
            if sum(directions)%n:
                continue
            pos = 0
            f,b,v = [0]*n,[0]*n,[0]*n
            flips = [0]*n
            for s in directions:
                v[pos]+=1
                edge = pos if s>0 else (pos-1)%n
                flips[edge]^=1
                (f if s>0 else b)[edge]+=1
                pos=(pos+s)%n
            j = sum(directions)//n
            assert pos==0 and all(f[i]-b[i]==j for i in range(n))
            assert set(flips)=={j%2}
            p = list(map(min,f,b))
            assert size==n*abs(j)+2*sum(p)
            assert all(v[i]==abs(j)+p[i-1]+p[i] for i in range(n))
            if j%2:
                assert size>=n and min(v)>=1
                if size==n:
                    assert len(set(directions))==1 and set(v)=={1}
            total+=1
    print(f'n={n}: {total:,} returning step lists from one origin, lengths 1 through {2*n+1}.')
    return total


def coarsen(n):
    # A fine position i lies immediately after mark i. Its coarser location
    # begins at the most recent retained mark.
    def restrict(i,keep):
        while i not in keep:
            i=(i-1)%n
        return i
    for k in range(3,n+1):
        for keep in combinations(range(n),k):
            counts=Counter(restrict(i,keep) for i in range(n))
            for t,i in enumerate(keep):
                assert counts[i]==(keep[(t+1)%k]-i)%n
            for length in range(3,k):
                for less in combinations(keep,length):
                    for i in range(n):
                        assert restrict(restrict(i,keep),less)==restrict(i,less)
            for direction in (-1,1):
                tour = [restrict((direction*i)%n,keep) for i in range(n+1)]
                exits = [u for u,v in zip(tour,tour[1:]) if u!=v]
                assert Counter(exits)==Counter(keep)
                assert Counter(tour[:-1])==counts


def counterexample():
    def record(x):
        return (1,)+tuple(y for bit in x for y in (bit,-bit))
    a = {record(x):1 for x in product((-1,1),repeat=4) if prod(x)==1}
    b = {record(x):1 for x in product((-1,1),repeat=4) if prod(x[:3])==1}
    assert len(a)==len(b)==8 and gram(a,9)==gram(b,9)
    first=record((1,1,1,1))
    change=record((1,1,1,-1))
    assert first in a and first in b and change in b and change not in a
    assert all(x.count(-1)==4 for x in a.keys()|b.keys())
    print('Equal pair counts, different admissible redistributions confirmed.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Please enable assertions.')
    print('Total unweighted rings:',sum(exhaustive(n) for n in range(3,6)))
    print('Total weighted test cases:',sum(weighted(n) for n in range(3,9)))
    print('Total closed records:',sum(histories(n) for n in range(3,9)))
    for n in range(3,11):
        coarsen(n)
    counterexample()
    print('All checks passed.')
