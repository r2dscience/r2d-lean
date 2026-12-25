"""Independent finite checks for the tables in Addendum 207."""
from collections import Counter
from itertools import product
from math import comb
from fractions import Fraction as F

def histories():
    for k in range(1,7):
        values=[]
        for n in range(2,6):
            ct=Counter(tuple(int(x<2) for x in h) for h in product(range(n),repeat=k))
            assert sum(ct.values())==n**k
            assert len(ct)==(1 if n==2 else 2**k)
            if n==2:
                assert ct[(1,)*k]==2**k
                continue
            assert all(v==2**sum(w)*(n-2)**(k-sum(w)) for w,v in ct.items())
            totals=Counter(map(sum,ct))
            assert all(totals[j]==comb(k,j) for j in range(k+1))
            coincident=sum(v**2 for v in totals.values())
            assert coincident==comb(2*k,k)
            U=F(1,k)/F(coincident,4**k)**2
            assert U==F(16**k,k*comb(2*k,k)**2)
            values.append(U)
            if k==2 and n in (3,4):
                height=[sum(v for w,v in ct.items() if sum(w)==j) for j in range(k+1)]
                assert height==([1,4,4] if n==3 else [4,8,4])
                assert F(sum(z*z for z in height),sum(height)**2)==(F(33,81) if n==3 else F(6,16))
                print('N =', n, 'word weights', [ct[w] for w in sorted(ct)],
                      'extensions',F(n**k,len(ct)), 'U =',U)
        assert len(set(values))==1
    print('History, fiber, collision and independent role checks passed.')

def repair():
    for n in range(2,7):
        for delta in [-2,-1,1,2]:
            # Different counts at the same fixed smaller catalogs.
            a=[3+x%7 for x in range(2**n)]
            b=[v+delta*(-1)**x.bit_count() for x,v in enumerate(a)]
            for i in range(n):
                assert all(a[x]+a[x^(1<<i)]==b[x]+b[x^(1<<i)] for x in range(2**n))
            for deg in range(n+2):
                g=[x**deg for x in range(2**n)]
                alt=sum(v*(-1)**x.bit_count() for x,v in enumerate(g))
                change=sum((y-x)*v for x,y,v in zip(a,b,g))
                assert change==delta*alt
    for i,j,k in [(3,4,5),(5,12,13),(0,1,1),(1,0,1)]:
        f,r=F(i,k),F(j,k)
        vals=[(333-108*t)/256 for t in [-r,r]]
        assert f*f+r*r==1 and sum(vals)/2==F(333,256)
        assert (max(vals)-min(vals))/2==F(27,64)*r
    print('Recovery criterion and sharp conditional error endpoints passed.')

if __name__ == '__main__':
    histories()
    repair()
