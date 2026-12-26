"""Independent numerical checks for Addendum 210, sections 19–22. Python 3, standard library."""
from math import pi, cos, sin, sqrt, fsum
from decimal import Decimal as D, localcontext
from itertools import product
def integrate(f,u,n=4096):
    """Composite Simpson sum for a continuous angular density."""
    assert n % 2 == 0
    h=u/n
    return h/3*(f(0)+f(u)+fsum((4 if j%2 else 2)*f(h*j) for j in range(1,n)))
def test_crossing(x,e,lam):
    def density(u,s):
        q=e*cos(u)
        t=x*(1+q)
        r=t/x-1
        C=1+s*x*(r-r**3)*sqrt(1-4*x-2*t)
        assert C>0
        return C/sqrt(1-(6+2*q)*x)
    def gap(u):
        return density(u,lam)-density(u,0)
    for u in (pi/7,pi/2,pi,7*pi/6,3*pi/2,2*pi):
        numeric=integrate(gap,u)
        exact=lam*x*(e*(1-e*e)*sin(u)+e**3/3*sin(u)**3)
        assert abs(numeric-exact)<3e-13,(x,e,lam,u,numeric,exact)
    return integrate(gap,pi/2)
def count_labels():
    """Repetitions are labels. Use a rational outward gain and nonzero reference."""
    from fractions import Fraction as Q
    from collections import Counter
    x,e=Q(1,16),Q(3,5)
    g=x*e*(1-2*e*e/3)
    assert g>0
    profiles=0
    for labels in product((-1,0,1), repeat=5):
        profiles+=1
        n=Counter(labels)
        ref=Q(7,4)
        out=Counter(ref+y*g for y in labels)
        at_return=Counter(ref+y*0 for y in labels)
        erased=Counter(b*y*g for y,b in product(labels,(-1,1)))
        assert at_return[ref]==5
        for y in (-1,0,1,2):
            assert out[ref+y*g]==n[y]
            assert erased[y*g]==n[y]+n[-y]
    for a,b in product((-1,0,1),repeat=2):
        for d in (0,g/4,g/2,g,2*g):
            common=max(a*g-d,b*g-d)<=min(a*g+d,b*g+d)
            assert common==(abs(a-b)*g<=2*d)
    print(f'Exact count checks on {profiles} five-label families and 45 closed error intervals.')
def run():
    count_labels()
    with localcontext() as ctx:
        ctx.prec=45
        piD=D("3.141592653589793238462643383279502884197169399")
        a=D('0.38709927')*D('149597870700')
        mu=D('1.32712440041279419e20')
        e=D('0.20563593')
        p=a*(1-e**2)
        x=mu/(D('299792458')**2*p)
        day=2*piD*(a**3/mu).sqrt()/86400
        scale=1296000*D('36525')/day
        v=x*e*(1-D(2)/3*e**2)
        mas=v*648000000/piD
        print(f'Period {day:.8f} days, x = {x:.11E}')
        print(f'Leading comparison {2*x*scale:.7f} vs {3*x*scale:.7f} arcsec per nominal Julian century')
        print(f'Angular difference {v:.9E} radians or {mas:.9f} mas at first p crossing for lambda=1')
        assert round(mas,5)==D('1.09747') and round(2*x*scale,2)==D('28.65') and round(3*x*scale,2)==D('42.98')
        assert (2/(1/(a*(1-e))+1/(a*(1+e)))-p).copy_abs()<D('1e-31')
    numeric=test_crossing(float(x),float(e),1)*648000000/pi
    print(f'By numerical integration of the two densities {numeric:.9f} mas')
    assert abs(numeric-float(mas))<1e-7
    for X,eps,s in product((float(x),.0005,.01,1/16),(.01,.2,float(e),.6,.95),(-1,-.4,0,.75,1)):
        test_crossing(X,eps,s)
    print('Four angular landmarks and two intermediate phases passed for 100 combinations of scale, eccentricity and profile.')
if __name__=='__main__':run()
