"""Integer checks for Why Three Dimensions? Python 3 standard library only."""
from itertools import product, combinations
from math import comb, isqrt, prod, factorial
from pathlib import Path
from fractions import Fraction
import csv

def rank(rows):
    basis = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in basis:
                basis[j] = v
                break
            u = basis[j]
            v = [u[j]*a - v[j]*b for a,b in zip(v,u)]
    return len(basis)

def catalogue():
    count = cases = 0
    for d in range(1,5):
        cube = list(product((0,1),repeat=d))
        for n in range(1,len(cube)+1):
            for X in combinations(cube,n):
                count += 1
                r = rank([(1,)+x for x in X])
                p = r - 1
                assert n <= 2**p
                if n<=r:
                    continue
                assert n>=4 and p>=2
                if p!=2:
                    continue
                cases += 1
                assert n==4
                cols=list(zip(*X))
                a,b=next((a,b) for a,b in combinations(cols,2)
                         if len(set(zip(a,b)))==4)
                assert all(len(set(q))==1 or q in (a,b) or
                           tuple(1-i for i in q) in (a,b) for q in cols)
    return count,cases

def cells(x,y,z):
    assert (x+y+z)%2==0
    a=(x+y+z)//2
    return a,x-a,y-a,z-a

def compatible(m,h):
    return prod(comb(2*m,m+x) if abs(x)<=m else 0 for x in h)

def exact_counts(m):
    # q <= log 2 < 1 requires sum(h_i^2) < 2m. Each |h_i|, |x|, |y|, |z| < sqrt(2m).
    # Sorted nonnegative triples have the same score as all permutations/signs.
    b=isqrt(2*m)
    # Common denominator of the ratios to the central binomial coefficient.
    w=[prod(m+i for i in range(1,b+1))]
    for i in range(1,b+1):
        a=w[-1]*(m+1-i)
        assert a%(m+i)==0
        w.append(a//(m+i))
    w0=w[0]**4
    amount=area=0
    for x in range(b+1):
        for y in range(x+1):
            if x*x+y*y>2*m:
                break
            # closest allowed continuation. The full count below validates this.
            z=(x+y)%2
            h=cells(x,y,z)
            if max(map(abs,h))<=b and 2*prod(w[abs(t)] for t in h)>=w0:
                area+=(1 if x==y else 2)*2**(int(x>0)+int(y>0))
            for z in range((x+y)%2,y+1,2):
                if x*x+y*y+z*z>2*m:
                    break
                h=cells(x,y,z)
                assert sum(h)==0 and sum(t*t for t in h)==x*x+y*y+z*z
                score=prod(w[abs(t)] for t in h)
                if 2*score>=w0:
                    perm=1 if x==z else 3 if x==y or y==z else 6
                    amount+=perm*2**(int(x>0)+int(y>0)+int(z>0))
    if m<=16:
        # Independent test via direct enumeration of both halves at every first-half total.
        labels=set()
        for a,d,e in product(range(-m,m+1),repeat=3):
            h=(a,d,e,-a-d-e)
            if abs(h[3])>m:
                continue
            ways=lambda g: factorial(4*m)//prod(factorial(m+i) for i in g)
            good=2*ways(h)*ways([-i for i in h])>=ways([0]*4)**2
            assert good==(2*compatible(m,h)>=comb(2*m,m)**4)
            if good:
                labels.add((a+d,a+e,-d-e))
        assert amount==len(labels) and area==len({(x,y) for x,y,z in labels})
    return (m,area,amount)

def run():
    count,cases=catalogue()
    print(f'{count} nonempty binary catalogues checked. {cases} have rank-two margins and changeable correspondence.')
    left,right = cells(3,3,0),cells(4,1,1)
    assert sum(t*t for t in right)==sum(t*t for t in left)==18
    print('Ratio for two equal-norm differences at m=3',Fraction(compatible(3,left),compatible(3,right)))
    rows=[exact_counts(m) for m in (1,2,3,4,8,16,64,256,1024,4096)]
    p=Path('verification')
    p.mkdir(exist_ok=True)
    with (p/'counts.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(('m','projected','full'))
        writer.writerows(rows)
    print('Threshold at half the peak verified for',len(rows),'sizes.')
if __name__=='__main__':
    run()
