"""Exact tests for R²D Addendum 197. Python 3.10+, standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")

def dot(a, b):
    return sum(x*y for x, y in zip(a,b,strict=True))

def rank(scores):
    if len(set(scores)) != len(scores):
        return None
    return tuple(sorted(range(len(scores)),key=scores.__getitem__))

def name(r):
    return "".join("ABCDEFG"[i] for i in r) if r is not None else "tie"

def paired(q):
    n=len(q)
    return [(a,n+1-a,b,n+1-b) for a,b in enumerate(q,1)]

def calibration(u,v,m):
    assert m>max(abs(u),abs(v))
    return (m+u,m-u,m+v,m-v)

def order(q,u,v,m):
    w=calibration(u,v,m)
    counts=[dot(r,w) for r in paired(q)]
    assert all(k==2*(len(q)+1)*m+u*(2*a-len(q)-1)+v*(2*b-len(q)-1)
               for a,(b,k) in enumerate(zip(q,counts),1))
    return rank(counts)

def crossovers(q):
    return sorted({F(q[j]-q[i],j-i) for i,j in combinations(range(len(q)),2)})

def cone_orders(q):
    r=crossovers(q)
    probes=[r[0]-1]+[(a+b)/2 for a,b in zip(r,r[1:])]+[r[-1]+1]
    out=set()
    for a in probes:
        u,v=-a.numerator,a.denominator
        for s in (-1,1):
            out.add(order(q,s*u,s*v,1+max(abs(u),abs(v))))
    assert None not in out
    assert len(out)==2*len(r)
    return out

X,Y=(1,2,3),(1,3,2)
refs=[(s*u,s*v) for u,v in [(1,0),(0,1),(-2,3)] for s in [1,-1]]
orders={q:[name(order(q,u,v,4)) for u,v in refs] for q in (X,Y)}
assert Counter(orders[X])=={"ABC":3,"CBA":3}
assert Counter(orders[Y])==Counter(map("".join,permutations("ABC")))
assert [sorted(c) for c in zip(*paired(X))]==[sorted(c) for c in zip(*paired(Y))]
for q in (X,Y):
    assert all(sum(row)==8 for row in paired(q))
    for a,b in combinations("ABC",2):
        assert sum(word.index(a)<word.index(b) for word in orders[q])==3
    assert order(q,0,0,4) is None
print("Common settings. Scores are exact extension counts.")
for i,(u,v) in enumerate(refs):
    w=calibration(u,v,4)
    print(f"  {(u,v)!s:9} {w}  "+"  ".join(
        f"{[dot(r,w) for r in paired(q)]} {orders[q][i]}" for q in (X,Y)))
assert [orders[q].count("ABC") for q in (X,Y)]==[3,1]
print("Every pair splits 3–3 in both. ABC occurs 3 times in I and once in II.")
print("The neutral setting ties all three.")

# Exhaust every positive integer setting for both sharp baseline tests.
for m in range(1,5):
    allowed=list(product(range(1-m,m), repeat=2))
    for q in permutations(X):
        strict={order(q,u,v,m) for u,v in allowed}-{None}
        assert len(strict)==(0 if m==1 else 2 if q[1]==2 else 6)
    common={order(Y,u,v,m) for u,v in allowed if order(X,u,v,m) is not None}-{None}
    assert len(common)==[0,4,4,6][m-1]
    print(f"M={m}. Strict orders of II at settings also strict in I = {len(common)}.")

for n in range(2,8):
    hist=Counter()
    for q in permutations(range(1,n+1)):
        h=cone_orders(q)
        rev=tuple(range(n,0,-1))
        assert (len(h)==2)==(q in (rev,rev[::-1]))
        if n==3:
            grid={order(q,u,v,4) for u,v in product(range(-3,4),repeat=2)}
            assert grid-{None}==h
            assert (q[1]==2)==(len(h)==2)
        hist[len(h)]+=1
    if n==4:
        assert hist=={2:2,8:10,12:12}
    assert sum(hist.values())==factorial(n)
    print(f"n={n}. Number of strict orders -> number of matchings {dict(sorted(hist.items()))}")

def nonlinear(a):
    return dot(a,a)+a[0]

A,B,C=paired(X)
assert tuple(i+k for i,k in zip(A,C))==tuple(2*j for j in B)
assert tuple(map(nonlinear,(A,B,C)))==(21,18,23)
h=(2,0,0,0)
ap,bp=[tuple(i+k for i,k in zip(r,h)) for r in (A,B)]
assert nonlinear(ap)==31 and nonlinear(bp)==32 and nonlinear((5,1,3,1))==41
assert nonlinear(ap)<nonlinear(bp)
print("Joint test gives BAC. A common addition reverses its B versus A comparison.")

def edges(h):
    return {(frozenset(w[:i]),a) for w in h for i,a in enumerate(w)}

def marginals(h):
    return Counter((x,y) for w in h for x,y in combinations(w,2))

def histories(steps):
    return {"".join(w) for w in permutations("ABCD") if edges([w])<=steps}

def splice_closed(h):
    for x,y in product(h,repeat=2):
        for i in range(1,len(x)):
            if set(x[:i])==set(y[:i]) and x[:i]+y[i:] not in h:
                return False
    return True

h1,h2={"ABCD","BADC"},{"ABDC","BACD"}
assert not h1 & h2 and marginals(h1)==marginals(h2)
assert edges(h1)==edges(h2) and histories(edges(h1))==h1|h2
families=0
for k in range(1,5):
    for hh in combinations(h1|h2,k):
        h=set(hh)
        assert (histories(edges(h))==h)==splice_closed(h)
        families+=1
print(f"Disjoint history test passed. Splicing checked on {families} nonempty families.")

# A direct certificate search for all proposed strict orders of three distinct
# 3-column rows with fixed totals 2 to 5. Every case must yield one certificate.
wins=losses=0
for total in range(2,6):
    rows=[(i,j,total-i-j) for i in range(total+1) for j in range(total-i+1)]
    weights=[w for w in product(range(1,2*total+3),repeat=3) if min(w)==1]
    values={x:[dot(w,x) for w in weights] for x in rows}
    for a,b,c in permutations(rows,3):
        possible=any(x<y<z for x,y,z in zip(values[a],values[b],values[c]))
        obstructed=any(all(u*(j-i)+v*(k-j)==0 for i,j,k in zip(a,b,c))
                       for u,v in product(range(1,total+1),repeat=2))
        assert possible != obstructed,(a,b,c)
        wins+=possible
        losses+=obstructed
print(f"Exact certificates for {wins+losses:,} proposed strict rankings. "
      f"{wins:,} integer witnesses and {losses:,} cancellations.")
print("All finite checks passed.")
