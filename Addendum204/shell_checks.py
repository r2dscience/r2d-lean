"""Finite checks for From π Before Radius to Hopf. Python 3.10+, standard library.
The first tests use integers. The last table uses floating point logarithms
of adjacent binomial ratios and symmetric finite differences.
"""
from bisect import bisect_right
from itertools import product
from math import log1p, sqrt, pi, gcd


def shell(i,j,l,h):
    return 2*(i*l+j*h), 2*(i*h-j*l), i*i+j*j-l*l-h*h


def signed_tests():
    tests = switches = 0
    axes = [(u,v) for u in range(1,5) for v in range(1,5) if gcd(u,v)==1]
    for i,j,l,h in product(range(-6,7),repeat=4):
        s = i*i+j*j+l*l+h*h
        if not s:
            continue
        x,y,z = shell(i,j,l,h)
        assert x*x+y*y+z*z == s*s
        assert (s+z, s-z) == (2*(i*i+j*j), 2*(l*l+h*h))
        assert s+x == (i+l)**2+(j+h)**2 and s-x == (i-l)**2+(j-h)**2
        assert s+y == (i+h)**2+(j-l)**2 and s-y == (i-h)**2+(j+l)**2
        for u,v in axes:
            t = u*u+v*v
            plus = (u*i+v*l)**2+(u*j+v*h)**2
            minus = (-v*i+u*l)**2+(-v*j+u*h)**2
            assert plus+minus == t*s
            assert plus-minus == (u*u-v*v)*z + 2*u*v*x
            switches += 1
        for a,b in ((0,1),(-1,0),(3,4),(-5,12)):
            assert shell(a*i-b*j,b*i+a*j,a*l-b*h,b*l+a*h) == tuple(
                (a*a+b*b)*k for k in (x,y,z))
        tests += 1
    print(tests, 'nonzero signed pairs and', switches, 'two-axis tests verified.')


def exact_comparison():
    total = 0
    for K in range(2,51):
        classes = [set() for _ in range(K)]
        for i,j in product(range(K),repeat=2):
            classes[(j-i)%K].add((i,j))
        for d,s in enumerate(classes):
            assert s == {(i,(i+d)%K) for i in range(K)}
            total += len(s)
        for m in range(1,K+1):
            assert len({m*i%K for i in range(K)}) == K//gcd(K,m)
    print(total, 'pairs of cyclic reference marks verified.')
    assert shell(2,0,1,1) == shell(-2,0,-1,-1) == (4,4,2)
    assert shell(2,0,1,-1) == (4,-4,2)
    assert shell(4,0,2,2) != shell(0,0,0,0)
    # Two copies with opposite third components give a zero interior read.
    assert all(x+y==0 for x,y in zip(shell(1,0,0,0),shell(0,0,1,0)))


def raw_estimates(m):
    h = m**(-0.25)
    hi,lo = (1+h)**2,(1-h)**2
    q = [0.0]
    for k in range(m):
        v=q[-1] + log1p((2*k+1)/(m-k))
        if v > hi:
            break
        q.append(v)
    labels = q[:0:-1]+q
    pairs = sorted(x+y for x in labels for y in labels if x+y <= hi)
    def c2(t):
        return bisect_right(pairs,t)
    def c3(t,cut=None):
        a = labels if cut is None else labels[:len(q)+int(cut*sqrt(m))]
        return sum(c2(t-z) for z in a)
    def c4(t):
        j = len(pairs)
        count=0
        for u in pairs:
            if u>t:
                break
            while j and pairs[j-1]+u > t:
                j -= 1
            count += j
        return count
    p = c2(1)/m
    l2 = (c2(hi)-c2(lo))/(2*h*m)
    band = c3(hi)-c3(lo)
    l3 = band/(2*h*m**1.5)
    l4 = (c4(hi)-c4(lo))/(2*h*m**2)
    # Hold the cut at 1/2 while the outer comparison changes.
    cap = (c3(hi,0.5)-c3(lo,0.5))/band
    return p, l3, l4/l2, l4/(l2*l3), cap


def table():
    print('m          P3        L3        L4/L2    L4/(L2 L3)   K at 1/2')
    for m in (256,4096,16384,262144):
        last=raw_estimates(m)
        print(f'{m:6}', *[f'{v:10.6f}' for v in last])
    targets = (pi,4*pi,pi,0.25,0.75)
    print('limit ', *[f'{v:10.6f}' for v in targets])
    assert max(abs(v/t-1) for v,t in zip(last,targets)) < 0.01
    print('Numerical convergence check only. No physical interpretation tested.')


def check_two_reports():
    """Compare every collision of complete readings in a signed integer box."""
    from collections import defaultdict
    marks = []
    for a,b,c,d in product(range(-4,5), repeat=4):
        n = a*a+b*b+c*c+d*d
        if n:
            marks.append((n,*shell(a,b,c,d)))
    for s,r,t in ((1,0,1),(3,4,5),(12,-5,13)):
        assert s > 0 and s*s+r*r == t*t
        reports = defaultdict(set)
        for n,x,y,z in marks:
            u = (n+z,n-z)
            w = (t*n+s*x+r*z,t*n-s*x-r*z)
            reports[u,w].add((n,x,y,z))
        count = 0
        for readings in reports.values():
            assert len({(n,x,abs(y),z) for n,x,y,z in readings}) == 1
            if len(readings) > 1:
                assert len(readings) == 2
                (_,_,a,_),(_,_,b,_) = readings
                assert a == -b and a != 0
                count += 1
        assert (len(marks),len(reports),count) == (6560,844,736)
        print(f'Axis ({s}/{t},0,{r}/{t}): 6560 marks, 844 joint reports, '
              '736 with two complete readings, zero after folding.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    signed_tests()
    exact_comparison()
    table()
    check_two_reports()
