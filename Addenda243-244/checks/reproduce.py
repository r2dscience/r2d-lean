"""Independent finite checks for Addenda 243 and 244. Python 3.10+, standard library.

The all-degree argument in §243.3 uses the published denominator identity.
This program checks its application on a finite grid. It assumes no values
of the positive coefficients in constructing either side.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb, gcd, log, pi
from cmath import exp

def coeffs(maximum):
    """Compute q*j=E4^3 prod_{n>=1}(1-q^n)^(-24), through q^(maximum+1)."""
    N = maximum + 1
    E = [1] + [0]*N
    for d in range(1, N+1):
        for i in range(d, N+1, d):
            E[i] += 240*d**3
    def multiply(a,b):
        return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(N+1)]
    v = multiply(E,multiply(E,E))
    for n in range(1, N+1):
        for _ in range(24):
            for j in range(n, N+1):
                v[j] += v[j-n]
    assert v[:2] == [1,744]
    return [0] + v[2:]

def primitive_table(w, bound):
    """Count rooted words by length, then remove repetitions by smaller totals."""
    letters = {(i,j):w[i+j-1] for i in range(1,bound+1) for j in range(1,bound+1)}
    masses = Counter()
    words = {(0,0):1}
    for r in range(1,bound+1):
        nxt = Counter()
        for (u,v),ways in words.items():
            for (i,j),mult in letters.items():
                if u+i<=bound and v+j<=bound:
                    nxt[u+i,v+j] += ways*mult
        for key,ways in nxt.items():
            masses[key] += Fraction(ways,r)
        words = nxt
    counts = {}
    for (i,j),mass in sorted(masses.items()):
        for d in range(2,gcd(i,j)+1):
            if i%d==0 and j%d==0:
                mass -= Fraction(counts[i//d,j//d],d)
        assert mass.denominator==1 and mass>=0
        counts[i,j]=int(mass)
    return counts

def check243():
    bound=8
    w=coeffs(bound**2)
    assert w[1:5]==[196884,21493760,864299970,20245856256]
    assert [w[1]-1-s for s in (0,24)]==[196883,196859]
    assert w[3]+comb(w[1],2)==w[4]
    assert round(log(196883),2)==12.19 and round(4*pi,2)==12.57
    counts=primitive_table(w,bound)
    assert len(counts)==bound**2
    for (i,j),number in counts.items():
        assert number==w[i*j], (i,j)
    for j in range(65):
        t=j*pi/16
        assert abs(abs((exp(-1j*t)+exp(-2j*t))/2)**2-(1+exp(1j*t).real)/2)<1e-12
    for N,M,L in product(range(1,9),repeat=3):
        assert Fraction(N,M)*Fraction(M,L)==Fraction(N,L)
    print('243: level counts, entropy comparison, 64 bidegrees, 65 phase samples and 512 clock ratios passed.')

def check244():
    labels='abcd'
    # T(a)=c, T(b)=d, T(c)=a, T(d)=b.
    step=dict(zip(labels,'cdab'))
    marks=dict(zip(labels,('uv','uvw','uv','u')))
    found={}
    for values in product((0,1),repeat=4):
        cls=dict(zip(labels,values))
        if cls['a']!=0 or cls['c']!=1 or sum(values)!=2:
            continue
        if not all(cls[step[x]]==1-cls[x] for x in labels):
            continue
        group=''.join(x for x in labels if cls[x]==0)
        found[group]=tuple(sum(len(marks[x]) for x in labels if cls[x]==i) for i in range(2))
    assert found=={'ab':(5,3),'ad':(3,5)}
    print('244: all 16 binary classifications checked. Admissible state-0 classes and counts:',found)
    assert len(set(permutations('0001114')))==len(set(permutations('0001222')))==140

if __name__=='__main__':
    check243()
    check244()
