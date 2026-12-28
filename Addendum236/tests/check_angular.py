from math import comb, factorial, pi, sin,radians,cos,acos,sqrt
import numpy as np
from scipy.special import sph_harm_y
from sympy import symbols, diff, Poly, legendre, simplify
q=symbols("q"); z=1-2*q; s=q*(1-q)
def F(l,m,q):
    return sum((-1)**k * comb(l,k)*comb(l,k+m)*q**k*(1-q)**(l-k) for k in range(l+1) if 0<=k+m<=l)
def w(l,m):return factorial(l+m)*factorial(l-m)
n=0
for l in range(13):
    Y=legendre(l,z); B=0
    for m in range(l+1):
        product=F(l,m,q)*F(l,-m,q)*(-1)**m
        assert Poly(product*factorial(l+m)**2-(diff(Y,q,m)**2)*s**m*factorial(l)**2,q).is_zero
        B+=(1 if m==0 else 2)*w(l,m)*product
        n += 1 if m==0 else 2
    assert Poly(B-factorial(l)**2,q).is_zero
print(n,'signed bins, exact identities and sums confirmed')
angles=np.linspace(0,pi,181); a=np.sin(angles/2)**2
err=0.
for l in range(13):
    for m in range(-l,l+1):
        result=w(l,m)/factorial(l)**2*abs(F(l,m,a)*F(l,-m,a))
        ref=4*pi/(2*l+1)*abs(sph_harm_y(l,m,angles,.22))**2
        err=max(err,float(np.max(np.abs(ref-result))))
print('max abs err all angles and bins',err)
assert err<1e-11
for angle in (22.6,acos(1/sqrt(3))*180/pi):
 for az in (0,45):
    t=radians(angle);p=radians(az)
    a,b,c=cos(t)**2,sin(t)**2*cos(p)**2,sin(t)**2*sin(p)**2
    E=(3*(a*a+b*b+c*c)-1)/2
    print(angle,az,E,1-E)
    assert abs(E-(3*a-1)**2/4-3*(b-c)**2/4)<1e-12
    assert abs(1-E-3*(a*b+b*c+c*a))<1e-12
