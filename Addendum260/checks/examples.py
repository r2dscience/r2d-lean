#!/usr/bin/env python3
"""Independent finite audits. No Lean imports and no external packages."""
from itertools import product, permutations, combinations
from fractions import Fraction
from functools import lru_cache
from math import log2, isclose

# Each graph consists of elementary permitted replacements on {0,1,2,3}.
# Reading an edge backwards preserves equality of readings.
points = range(4)
pair_set = list(combinations(points, 2))
readings = list(product((0, 1),repeat=4))
def same(c):
    return {(i,j) for i in points for j in points if c[i] == c[j]}
two = 0
for mask in product((False,True),repeat=6):
    edges = [pair for pair,on in zip(pair_set,mask) if on]
    pairs = {(i,i) for i in points} | set(edges) | {(j,i) for i,j in edges}
    for k in points:
        pairs |= {(i,j) for i in points for j in points if (i,k) in pairs and (k,j) in pairs}
    num = len({min(j for j in points if (i,j) in pairs) for i in points})
    stable = [f for f in readings if all(f[a] == f[b] for a,b in edges)]
    exact = [f for f in stable if same(f) == pairs and len(set(f)) == 2]
    assert len(stable) == 2**num
    assert len(exact) == (2 if num == 2 else 0)
    if exact:
        two += 1
        assert all(a+b == 1 for a,b in zip(*exact))
        assert all(len({f[i] for i in points if exact[0][i] == c}) == 1
                   for f in stable for c in [0,1])
assert two == 19
print("64 four-point exchange graphs checked, including",two,"with two components.")
assert all(any(same(f) != same([f[i] for i in p]) for p in permutations(points))
           for f in readings if len(set(f)) == 2)
balanced = {frozenset(same(f)) for f in readings if sum(f) == 2}
assert len(balanced) == 3
print("14 onto binary readings checked. Three distinct unlabeled balanced partitions.")
row, col = (0,0,1,1),(0,1,0,1)
assert sorted(row) == sorted(col) and (0,1) in same(row) - same(col)
assert (0,2) in same(col) - same(row)
for copies in product(range(1,5),repeat=4):
    expanded = [row[i] for i in points for _ in range(copies[i])]
    assert len(set(expanded)) == 2
print("256 patterns of positive copy numbers preserve two local classes.")

@lru_cache(None)
def plans(d):
    out=[None]
    if d:
        out.extend(product(plans(d-1), repeat=2))
    return tuple(out)
def words(t):
    if t is None:
        return ['']
    return [str(b)+w for b,c in enumerate(t) for w in words(c)]
def asks(t):
    return 0 if t is None else 1+sum(asks(c) for c in t)
def fair(ws):
    return [Fraction(1, 2**len(w)) for w in ws]
for t in plans(4):
    ws = words(t)
    assert len(ws) == asks(t)+1 <= 16
    assert (len(ws) == 16) == all(len(w) == 4 for w in ws)
    assert all(not a.startswith(b) for a,b in permutations(ws,2))
    assert sum(fair(ws)) == 1
print(len(plans(4)), "ordered binary plans of height at most four checked.")
ws = words(((None,(None,None)),None))
assert ws == ['00','010','011','1']
probs = fair(ws)
assert probs == [Fraction(i,8) for i in [2,1,1,4]]
mean = sum(p*len(w) for p,w in zip(probs,ws))
assert mean == Fraction(7,4)
assert isclose(-sum(p*log2(p) for p in probs),float(mean))
assert sum(map(len,ws)) == 9
assert Fraction(sum(w[0]=='1' for w in ws),len(ws)) == Fraction(1,4)
print("Figure records",ws,"with fair local probabilities",list(map(str,probs)))
print("Fair local sampling: mean length 7/4. Uniform over leaves: mean length 9/4.")
print("All finite checks passed.")
