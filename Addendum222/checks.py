"""Exact independent checks. Python 3.10 or later. No external packages."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations, permutations, combinations_with_replacement
from math import comb,prod,factorial
from pathlib import Path
import csv

def all_counts(m):
    """Full, unthresholded support via direct enumeration of cell tables."""
    w={i:comb(2*m,m+i) for i in range(-m,m+1)}
    values={}
    for a,b,c in product(w,repeat=3):
        d=-a-b-c
        if d not in w:continue
        x,y,z=a+b,a+c,a+d
        assert abs(x)+abs(y)+abs(z)<=2*m and (x+y+z)%2==0
        assert a*a+b*b+c*c+d*d==x*x+y*y+z*z
        values.setdefault((x,y),{})[z]=w[a]*w[b]*w[c]*w[d]
    assert len(values)==8*m*m+4*m+1
    for (x,y),v in values.items():
        b=2*m-abs(x)-abs(y)
        assert set(v)==set(range(-b,b+1,2))
        for z,n in v.items():
            assert n==v[-z]
            if 0<=z<b: assert n>v[z+2]
            assert (v.get(z-2,0)>v.get(z+2,0))==(z>0)
        assert len({(n,v.get(z-2,0)) for z,n in v.items()})==len(v)
    return len(values),sum(map(len,values.values()))

def image(scene,t):
    return tuple(sorted(a-t*d for a,d in scene))

def parallax(ts,weights):
    base=[[],[]]
    for v in product((0,1),repeat=len(ts)):
        L=4+sum(i*t*b for i,t,b in zip(v,ts,weights))
        d=2+sum(i*b for i,b in zip(v,weights))
        base[sum(v)%2].append((L,d))
    return base

def check_parity(ts):
    k=len(ts)
    weights=[(max(ts)-min(ts)+2)**j for j in range(k)]
    even,odd=parallax(ts,weights)
    assert len(even)==len(odd)==2**(k-1)
    assert min(d for a,d in even)==2<min(d for a,d in odd)
    for t in (*ts,-3,13,Q(1,2)):
        p,r=image(even,t),image(odd,t)
        assert (p==r)==(t in ts)
        if t in ts:assert len(set(p))==len(p)
        for j in range(k+1):
            expected=0 if j<k else factorial(k)*prod(b*(t-u) for b,u in zip(weights,ts))
            assert sum(v**j for v in p)-sum(v**j for v in r)==expected

def adaptive(L,R):
    def delta(x):
        return min(b-a for a,b in combinations(x,2))
    l,r=delta(L),delta(R)
    t=Q(l,l+r+max(R)-min(R))
    entries=sorted((1-t)*x+t*y for x,y in product(L,R))
    assert min(b-a for a,b in zip(entries,entries[1:]))==t*r
    lo,hi=min(R),max(R)
    for x,y in product(L,R):
        K=hi-lo+1
        label=K*x+y
        assert divmod(label-lo,K)==(x,y-lo)

def catalogue():
    groups=0
    for k in range(1,9):
        for ts in combinations(range(8),k):
            check_parity(ts);groups+=1
    supports=[c for k in range(2,6) for c in combinations(range(-3,4),k)]
    for L,R in product(supports,repeat=2):adaptive(L,R)
    print(f'{groups} parity schedules and {len(supports)**2} pairs of endpoint supports verified.')
    cells=list(product((0,1),repeat=2))
    # Paired answers after each possible reversible reclassification.
    weights=[1,-1,-1,1]
    res=Counter()
    for perm in permutations(cells):
        d=[sum(w*p[j] for p,w in zip(perm,weights)) for j in range(2)]
        res[any(d)]+=1
    assert res=={False:8,True:16}
    print('All 24 changes of reference checked. 16 expose the agreement contrast.')
    # Square moment and code test independent of label matching.
    sets=list(product((3,4,5),(0,1,2)))
    for n in (1,2,3,4):
        observed=set()
        for scene in combinations_with_replacement(sets,n):
            marks=[(l,l-r) for l,r in scene]
            t=Q(1,4)
            assert sum((l-r)**2 for l,r in scene)*t*(1-t)==sum(
                (1-t)*l*l+t*r*r-((1-t)*l+t*r)**2 for l,r in scene)
            key=tuple(image(marks,Q(j,n)) for j in range(n+1))
            assert key not in observed
            observed.add(key)
        assert len(observed)==comb(len(sets)+n-1,n)
    print('Unlinked recovery and moment identity checked for all 714 scenes on a nine-pair grid, sizes 1 to 4.')

if __name__=='__main__':
    catalogue()
    p=Path('verification')
    p.mkdir(exist_ok=True)
    with (p/'checks.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(('m','projected-pairs','full-triples'))
        for m in range(1,17):writer.writerow((m,*all_counts(m)))
    print('Factorial comparisons verified for every feasible triple through m=16.')
