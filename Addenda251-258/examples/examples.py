"""Exact checks of the concrete examples, independent of Lean.
Run Python 3.9 or later with assertions enabled. Uses only integer and
rational arithmetic. No numerical simulation of the Gaussian axioms.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
import subprocess, sys

if not __debug__:
    raise RuntimeError("Run without -O so all assertions are active.")

# 251. Compute traces by operating on the ten positions of the paired system.
n = 0
for p in permutations(range(5)):
    neg = sum(p[i] > p[j] for i, j in combinations(range(5), 2)) % 2
    a = [(i, s) for i in range(5) for s in (0, 1)]
    z = a.copy()
    for k in range(1, 13):
        z = [(p[i], s ^ neg) for i, s in z]
        fixed = sum(x == y for x, y in zip(a, z))
        rows = sum(z[2*i][0] == i for i in range(5))
        sign = (-1) ** (k*neg)
        assert fixed - rows == sign * (rows - 1) + sign
        n += 1
print("251   Signed completion passed for all 120 permutations through 12 powers,", n, "checks.")

# 252. Count the alternatives directly before applying the prime test.
for a in (6, 24):
    steps = list(product([-1, 1], repeat=4))
    steps += [tuple(1 if i < 24 + c else -1 for c in (1, 1, 1, a)) for i in range(48)]
    assert len(set(steps)) == 16 and len(steps) == 64
    assert [sum(col) for col in zip(*steps)] == [2, 2, 2, 2*a]
    fixed = [i for i in range(5) if (i**4 - a) % 5 == 0]
    assert fixed == ([1,2,3,4] if a == 6 else [])
print("252   Both lists contain 64 alternatives and all 16 signs. Fixed roots at 5 are 4 and 0.")

# 253. Enumerate all chart pairings and the squared endpoints of binary records.
binary = list(product(range(2), repeat=2))
read = [(a,b,a^b) for a,b in binary]
for i,j in permutations(range(3), 2):
    assert sorted((x[i],x[j]) for x in read) == binary
for k in range(1, 15):
    assert sum(sum(z)**2 for z in product((-1,1), repeat=k)) == k*2**k
print("253   All six binary charts and endpoint second moments through length 14 passed.")

# 254. Direct graph intersections without using the seam equation.
def shift(x,m):
    return (2*x[-1] % m,)+x[:-1]

for D, bound in [(1,100),(3,24),(9,3)]:
    for m in range(2,bound+1):
        totals = sum(shift(shift(x,m),m) == x for x in product(range(m),repeat=D))
        assert totals == gcd(3,m)
for D in [3**k for k in range(7)]:
    for v in [Q(1,100), Q(2,D), Q(1), Q(5)]:
        d = max(Q(0), 1-1/(v*D))
        assert (d >= Q(1,2)) == (v >= Q(2,D))
        assert v*(1-d)/2 <= Q(1,2*D)
print("254   Direct graph intersections at 1, 3 and 9 positions and rational depth checks passed.")

# 255. Count bounded records and profiles with genuinely unequal lengths.
def bounded(k):
    return sum(2*x < 2**k for x in range(2**k))
def slots(a,k):
    return sum(max(k-d, 0) for d in a)
for i,j in product(range(1,7),repeat=2):
    assert bounded(i+j)==2*bounded(i)*bounded(j)
for a in product(range(5), repeat=3):
    for i,j in product(range(9),repeat=2):
        gain=slots(a,i+j)-slots(a,i)-slots(a,j)
        assert 0 <= gain <= sum(a)
        assert (gain==sum(a))==(min(i,j)>=max(a))
        assert slots([3*d for d in a], 3*i)==3*slots(a,i)
print("255   Binary joining and 10,125 delay and window combinations passed.")

# 256. Test the actual words rather than the rank law.
counts=[sum(sum(word)%2==0 for word in product(range(3),repeat=k)) for k in range(11)]
assert all(2*c==3**k+1 for k,c in enumerate(counts))
print("256   Joint closure counts at lengths 1 through 6 are", counts[1:7])

# 257. Compare the empirical sets of successful positive returns.
for k in range(2,12):
    for m in range(1,81):
        f=sum(1<Q(j,m)<k for j in range(1,k*m+1))
        g=sum(1<Q(m,j)<k for j in range(1,m+1))
        assert f-k*g==k-1-m%k
print("257   Both directed counts passed at 800 window and resolution choices.")
sys.stdout.flush()
subprocess.run([sys.executable,str(Path(__file__).with_name('check_reference.py'))],check=True)

