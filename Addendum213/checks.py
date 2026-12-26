"""Independent arithmetic checks. Standard library only."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import comb, pi
if not __debug__: raise RuntimeError("Assertions must be enabled")
all4=list(product(range(2),repeat=4))
counts=lambda x: (sum(x[:2]),sum(x[2:]))
cross=lambda x: (x[0]+x[2],x[1]+x[3])
freq=lambda f: Counter(map(f,all4))
pairs=lambda f: sum(f(a)==f(b) for a,b in product(all4,repeat=2))
assert (freq(sum)[2],freq(counts)[1,1],freq(counts)[2,0])==(6,4,1)
assert freq(counts)==freq(cross) and pairs(counts)==pairs(cross)==36 and pairs(sum)==70
assert any(counts(a)==counts(b) and cross(a)!=cross(b) for a,b in product(all4,repeat=2))
print('Four places: all 16 assignments and 256 ordered pairs, including the crossed grouping.')
def corr(p):
    return [sum(x*p[i+r] for i,x in enumerate(p) if 0<=i+r<len(p)) for r in range(1-len(p),len(p))]
assert corr([1,5,6])==corr([3,7,2])==[6,35,62,35,6]
center=lambda n:F(comb(2*n,n),4**n)
def binom(n,q):
    return [comb(n,k)*q**k*(1-q)**(n-k) for k in range(n+1)]
def coeff(n,q):
    return 1/(n*sum(x*x for x in binom(n,q)))
for n in range(1,33):
    w=[comb(n,j) for j in range(n+1)]
    assert corr(w)==[comb(2*n,j) for j in range(2*n+1)]
    assert all(w[k]*(n-k)==w[k+1]*(k+1) for k in range(n))
    vals=[]
    for i in range(21):
        q=F(i,20); t=4*q*(1-q)
        p=binom(n,q); b=binom(n,t); d=corr(p)
        assert sum(d)==sum(p)==sum(b)==1 and max(d)==d[n]
        assert d[n]==sum(x*center(j) for j,x in enumerate(b))
        assert (n+1)*t*sum(x/(j+1) for j,x in enumerate(b))==1-(1-t)**(n+1)
        assert sum(j*x for j,x in enumerate(b))==n*t
        a=coeff(n,q)
        assert sum(x/d[n] for x in d)==n*a
        if t:
            m=float(n*t)
            assert 1/(pi*(m+1))**.5<=float(d[n])<=1/(pi*m)**.5+1/(2*m)
        vals.append(a)
    assert vals==vals[::-1] and len(set(vals))==11 and vals[:11]==sorted(vals[:11])
print('672 exact rational profiles for N = 1..32, with agreement, moments, area and bias recovery.')
print('The real-valued envelope was also checked numerically on all 608 interior profiles.')
u0,l0=F(5),F(0)
for n in range(1,501):
    u=1/(n*center(n)**2); l=(1-F(1,4*n))*u
    assert l0<l<u<u0 and float(l)<pi<float(u)
    l0,u0=l,u
print('500 nested balanced intervals. Rational endpoints, numerical containment check.')
from pathlib import Path
import re
s=next(Path('text').glob('*.md')).read_text()
for n in (4,10,30,100,500):
    a=coeff(n,F(1,2)); y=coeff(n,F(1,4))/a
    row='| '+str(n)+' | '+' | '.join(f'{float(x):.6f}' for x in (a,n*a*a,y,F(1,4)+y*y))+' |'
    assert row in s,row
for regex,n in [(r"\*\*Corollary 213\.(\d+) ",2),(r'^## 213\.(\d+)\.',18),(r'\*\*Theorem 213\.(\d+) ',11),(r'\\qquad \(213\.(\d+)\)',28)]:
    assert list(map(int,re.findall(regex,s,re.M)))==list(range(1,n+1))
print('All five numerical rows, 18 sections, 11 numbered theorems, two corollaries and 28 numbered displays checked.')
