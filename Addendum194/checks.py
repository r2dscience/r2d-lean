#!/usr/bin/env python3
"""Independent finite enumeration. No cryptographic construction or security claim."""
from collections import Counter
from fractions import Fraction
from itertools import product, permutations

def deficiency(adj):
    n = len(adj)
    return max(len(S) - len(set().union(*(adj[i] for i in S)))
               for mask in range(1 << n)
               for S in [[i for i in range(n) if mask >> i & 1]])

def match_size(adj):
    n = len(adj)
    return max(sum(p[i] in adj[i] for i in range(n))
               for p in permutations(range(n)))

def view_tv(f, n):
    # Includes a special failure outcome n, absent from the target distribution.
    counts = Counter(f)
    return Fraction(sum(abs(counts[j] - (j < n)) for j in range(n + 1)), 2*n)

n = 3
hist = Counter()
view_checks = regular_checks = 0
for mask in range(1 << (n*n)):
    adj = [{j for j in range(n) if mask >> (i*n+j) & 1} for i in range(n)]
    d = deficiency(adj)
    assert match_size(adj) == n-d
    hist[d] += 1
    # Failure is allowed exactly when a source has no permitted target.
    outputs = [row or {n} for row in adj]
    assert min(view_tv(f,n) for f in product(*outputs)) == Fraction(d,n)
    view_checks += 1
    regular_checks += all(adj)
assert hist == Counter({0:247,1:231,2:33,3:1})
print("3x3 graphs:",sum(hist.values()),"; deficiency histogram:",dict(sorted(hist.items())))
print("Minimum total variation:",view_checks,"graphs, including",regular_checks,"with no empty source row")
adj = [{0},{0},{1,2},{2,3}]
assert deficiency(adj) == 1 and match_size(adj) == 3
print("Four-realization obstruction: deficit = 1; optimum = 3")

def compositions(n):
    if n == 0:
        yield ()
    else:
        for a in range(1,n+1):
            for rest in compositions(n-a):
                yield (a,)+rest
chains = 0
for n in range(1,9):
    for L in compositions(n):
        for k in range(n+2):
            failed = sum(sum(x+k >= l for x in range(l)) for l in L)
            assert failed == sum(min(k,l) for l in L) >= min(k,n)
            chains += 1
print("Chain-size / advance checks:",chains)

for bits in (1,2,3,8,16):
    n = 2**bits
    for k in (0,1,2,3,n,n+1):
        assert sum(x+k>=n for x in range(n)) == min(k,n)
    assert len({(x+1)%n for x in range(n)}) == n
print("Counter checks: exact cyclic permutation and directed loss at 1, 2, 3, 8, 16 bits")

a = {(0,0),(1,1)}
b = {(0,1),(1,0)}
assert all(Counter(x[i] for x in a) == Counter(x[i] for x in b) for i in (0,1))
assert a.isdisjoint(b)
print("Joint parity: identical marginals, disjoint joint relation")

# Conditional common receiver score: discrete weights 0..K, two transcript classes.
K=4
checks=0
for N in range(1,9):
    for p0,q0 in product(range(N+1),repeat=2):
        p=(p0,N-p0); q=(q0,N-q0)
        for r in product(range(K+1),repeat=2):
            diff=sum((q[i]-p[i])*r[i] for i in range(2))
            count_tv=sum(max(q[i]-p[i],0) for i in range(2))
            assert diff<=K*count_tv
            checks+=1
print("Scaled common-decoder inequalities:",checks)
print("All tests passed.")
