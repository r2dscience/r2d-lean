"""Independent count, calibration and quadrature checks for Addendum 210.
Only the Python standard library is needed. Decimal inputs are nominal.
"""
from math import gcd
from itertools import product
from fractions import Fraction as Q
from decimal import Decimal as D, localcontext
from collections import Counter

def directions():
    total=0
    for k in range(1,51):
        for h in range(k):
            for l in (1,4,9):
                first=next(t for t in range(1,l*k+1)
                           if t%l==0 and (t//l*h)%k==0)
                assert first==l*(k//gcd(k,h))
                total+=1
        for n in range(k+1):
            assert set(Counter((n*h)%k for h in range(k)).values())=={gcd(k,n)}
    assert [h for h in range(12) if h*4%12==4]==[1,4,7,10]
    print(f'{total} first returns. Endpoint multiplicities verified on clocks of size 1 through 50.')

def catalogs():
    tests=0
    for n in [(4,4),(2,3,4),(3,3,3)]:
        words=list(product(*(range(k) for k in n)))
        for d in product(*(range(1,k+1) for k in n)):
            def ok(w,z):
                return all((x-y)%k<h for x,y,k,h in zip(w,z,n,d))
            N=1
            for h in d: N*=h
            for w in words:
                compatible=[z for z in words if ok(w,z)]
                assert len(compatible)==N
                for z in compatible:
                    for i,k in enumerate(n):
                        assert sum(ok(w[:i]+(s,)+w[i+1:],z) for s in range(k))==d[i]
                        tests+=1
    print(f'{tests} conditional counts checked by complete enumeration of 67 profiles.')

def ratios():
    n=0
    for b in (Q(-3),Q(-1),Q(0),Q(1),Q(4)):
        for d in range(-4,5):
            C=lambda t: 1+b*t+d*t*t
            for j in range(4,36):
                t=Q(1,2**j)
                g=lambda s: (C(s)-1)/s
                test=2*(1-C(t/2)/C(t))/t
                assert test*C(t)==2*g(t)-g(t/2)
                assert test*C(t)==b+Q(3,2)*d*t
                assert abs(g(t)-b)<=abs(test*C(t)-b)
                n+=1
    print(f'{n} exact two-shell differences and normalized slopes.')

def certificate():
    with localcontext() as ctx:
        ctx.prec=68
        e=D('0.20563593')
        a=D('0.38709927')*149597870700
        mu=D('132712440041279419000')
        x=mu/(D(299792458)**2*a*(1-e*e))
        pi=D('3.1415926535897932384626433832795028841971693993751058209749445923078')
        T=2*pi*(a**3/mu).sqrt()/86400
        unit=1296000*36525/T
        coeff=D(3)/8*(36+2*e**2)
        lower=(3*x+coeff*x**2)*unit
        upper=lower+512*x**3*unit
        assert D('42.98048057139') < lower < upper < D('42.98048057140')
        assert D('42.98047540973') < 3*x*unit < D('42.98047540974')
        print(f'Mercury x={x:.16g}, p={a*(1-e**2):.14f} m, nominal period={T:.16f} days.')
        print(f'Leading={3*x*unit:.14f}, full lower={lower:.14f}, upper={upper:.14f}, nominal arcsec/cy.')
        print(f'Four-sample to integral bound={512*x**3*unit:.9g} nominal arcsec/cy.')
        for x in (x,D(1)/16,D(1)/32):
            for i in range(1,101):
                c=D(1-i*i)/D(1+i*i)
                s=D(2*i)/D(1+i*i)
                qs=[e*c,-e*s,-e*c,e*s]
                w=lambda q: (1-(6+2*q)*x).sqrt()
                terms=[1/w(q)-1 for q in qs]
                four=sum(terms)/4
                assert 0 <= four-(3*x+coeff*x*x) <= 512*x**3
                for scale in (-1,1):
                    def altered(t):
                        r=t/x-1
                        return 1+scale*x*(r-r**3)*(1-4*x-2*t).sqrt()
                    new=[altered(x*(1+q))/w(q)-1 for q in qs]
                    assert abs(sum(new)/4-four)<D('1e-62')
                    assert any(a!=b for a,b in zip(terms,new))
        print('300 four-sample estimates and 600 changes of the radial calibration.')

if __name__=='__main__':
    directions()
    catalogs()
    ratios()
    certificate()
    print('All exact finite checks passed.')
