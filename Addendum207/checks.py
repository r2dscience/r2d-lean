"""Exact finite checks for Addendum 207, Occupancy Before Observation.

Run with Python 3.10+ and the standard library. Fractions are exact.
The response mesh is a mesh of expectations, not a joint sample space.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt


def parity(x):
    return (-1)**x.bit_count()


def theta(x, y, n, t, f):
    """Entry (x,y) of the odd or even state from equation (207.24)."""
    M = 1 << n
    if x == y:
        return (1+t*parity(x))/M
    if y == (M-1)^x:
        return (f if n % 2 else f*(1+t*parity(x)))/M
    return F(0)


def test_state(n, t, f):
    t,f = map(F,(t,f))
    M = 1 << n
    mate = lambda x: x^(M-1)
    r = lambda x,y: theta(x,y,n,t,f)
    assert sum(r(x,x) for x in range(M)) == 1
    assert sum(parity(x)*r(x,x) for x in range(M)) == t
    assert sum(r(x,mate(x)) for x in range(M)) == f
    good = True
    for x in range(M):
        y=mate(x)
        assert r(x,y) == r(y,x)
        assert parity(y) == (-1)**n*parity(x)
        good &= (r(x,x)>=0 and r(x,x)*r(y,y)>=r(x,y)**2)
    assert good == (t*t+f*f<=1 if n%2 else max(abs(t),abs(f))<=1)
    if not good:
        return
    # Every one-site omission gives exactly the normalized identity.
    # Tracing out further sites therefore yields all proper marginals.
    for i in range(n):
        b=1<<i
        for x in range(M):
            if x&b:
                continue
            for y in range(M):
                if not y&b:
                    assert r(x,y)+r(x|b,y|b) == (F(2,M) if x==y else 0)
    if n >= 3:
        # C=4A/sqrt(3). Omit all labels beyond the first three for n>3.
        def area_count(x):
            a,b,c = (1+((x>>k)&1) for k in range(3))
            return a*b+b*c+c*a
        m = sum(r(x,x)*area_count(x) for x in range(M))
        v = sum(r(x,x)*(area_count(x)-m)**2 for x in range(M))*F(3,16)
        assert m == F(27,4)
        assert v == (333-108*(t if n==3 else 0))/256


def test_catalog():
    # All three-bit count tables whose pair cells have common sum S.
    # Equal pair marginals force each omitted bit to complement the count.
    for S in range(1,26):
        for ev in range(S+1):
            w = [ev if parity(x)==1 else S-ev for x in range(8)]
            for i,j in combinations(range(3),2):
                for bits in product(range(2),repeat=2):
                    assert sum(w[x] for x in range(8)
                               if (x>>i&1,x>>j&1)==bits)==S
            t=F(2*ev-S,S)
            assert v_from_counts(w)==(333-108*t)/256
    assert v_from_counts([int(parity(x)==1) for x in range(8)]) == F(15,16)**2
    assert v_from_counts([int(parity(x)==-1) for x in range(8)]) == F(21,16)**2


def v_from_counts(w):
    # Independent check from the determinants of vertices on three rays.
    # Scale x coordinates by 2 and y coordinates by 2/sqrt(3).
    C=[]
    for x in range(8):
        a,b,c = (1+((x>>k)&1) for k in range(3))
        det=(-b-2*a)*(-c)-(-c-2*a)*b
        C.append(F(det,2))
    avg=sum(y*z for y,z in zip(w,C))/sum(w)
    return F(3,16)*sum(y*(z-avg)**2 for y,z in zip(w,C))/sum(w)


def test_recombination():
    for a,b,c in product(range(12),range(12),range(-12,13)):
        if not a+b:
            continue
        Q=lambda r,s: a*r*r+2*c*r*s+b*s*s
        assert (c*c<=a*b) == ((a-b)**2+4*c*c <= (a+b)**2)
        if c*c>a*b:
            r,s=(c,-a) if a else (-(b+1)*c,1)
            assert Q(r,s)<0
        for r,s in product(range(-3,4),repeat=2):
            assert Q(r,s)+Q(-s,r) == (a+b)*(r*r+s*s)
            if c*c<=a*b:
                assert Q(r,s)>=0
                assert a*Q(r,s)==(a*r+c*s)**2+(a*b-c*c)*s*s


def grid(m):
    return sum(2*isqrt(m*m-i*i)+1 for i in range(-m,m+1))


if __name__=='__main__':
    test_catalog()
    test_recombination()
    for n in (2,3,4,5):
        for j,k in product(range(-5,6),repeat=2):
            test_state(n,F(j,5),F(k,5))
    print('Exact catalog, recombination, positivity, marginal and area checks passed.')
    print('m       disk points      disk area      square area')
    for m in (10,100,1000,10000):
        D=grid(m)
        print(f'{m:5} {D:13} {D/(m*m):14.8f} {(2*m+1)**2/(m*m):16.8f}')
