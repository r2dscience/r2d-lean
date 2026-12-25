"""Independent orbital checks for R²D Addendum 210. Run with Python 3.9+.
Only the Python standard library is used. This is a finite numerical check,
not a fit to tracking data. All physical inputs are collected below.
"""
import cmath
from fractions import Fraction as Q
from math import cos, expm1, fsum, isclose, log1p, pi, sin, sqrt

# JPL https://ssd.jpl.nasa.gov/astro_par.html and /planets/approx_pos.html Table 1
C = 299792458
AU = 149597870700
GM_SUN = 1.32712440041279419e20
M_SUN = GM_SUN / C**2  # mass length in m
A_MER = 0.38709927 * AU
E_MER = 0.20563593
T_DAYS = 2 * pi * sqrt(A_MER**3 / GM_SUN) / 86400
AS = 180 * 3600 / pi
ORBIT_CY = 36525 / T_DAYS
# GRAVITY 2020 Table E.1, https://arxiv.org/pdf/2004.07187
A_S2 = 125.058e-3 * 8246.7 * AU
E_S2 = 0.884649
M_S2 = 4.261e6 * M_SUN

def cis(t):
    return cmath.exp(1j*t)

def point(a, A, B, b):
    return a*(A*cis(b)+B.conjugate()*cis(-b))**2

def shape(A, B):
    return -2*A*B.conjugate(), abs(A)**2-abs(B)**2

def checked(condition, label):
    if not condition:
        raise ArithmeticError(label)

def hopf():
    count = 0
    for eccentricity in [0.0, 0.03, E_MER, 0.6, E_S2, 0.991]:
        j = sqrt(1-eccentricity**2)
        for omega in [0., 0.9, 2.6]:
            A = sqrt((1+j)/2)*cis(omega/2)
            B = -eccentricity/sqrt(2*(1+j))*cis(-omega/2)
            E, J = shape(A,B)
            checked(abs(E-eccentricity*cis(omega))<2e-14 and abs(J-j)<2e-14, 'elements')
            checked(abs(abs(E)**2+J**2-1)<2e-14,'Hopf sphere')
            for i in range(97):
                b = i*pi/97
                w = point(1,A,B,b)
                exact = cis(omega)*(cos(2*b)-eccentricity+1j*j*sin(2*b))
                checked(abs(w-exact)<2e-14,'ellipse')
                phase = 0.331
                U,V = A*cis(phase), B*cis(phase)
                checked(abs(point(1,U,V,b)-point(1,A,B,b+phase))<2e-14,'gauge')
                for delta in [-1.0,0.0,5.01866e-7,0.021,1.1]:
                    U,V = A*cis(delta/2),B*cis(-delta/2)
                    checked(abs(shape(U,V)[0]-cis(delta)*E)<2e-14,'relative phase')
                    checked(abs(point(1,U,V,b)-cis(delta)*w)<2e-14,'rotation')
                    count += 1
    print('Hopf shape and rotation checks:', count)
    for k in range(-12,13):
        faithful = all(len({(k*i)%n for i in range(n)}) == n for n in range(2,14))
        checked(faithful==(abs(k)==1),'clock test')
    for n in range(2,33):
        for h in range(n):
            checked(len({(i+h)%n for i in range(n)})==n,'permutation')
    print('Clock multipliers -12..12 and all return translations on 2..32 labels passed.')

def turning_test():
    # Exact rational identity for dphi/dchi using p=1, geometrized units.
    count = 0
    for x in [Q(1,40000000),Q(1,25),Q(1,10)]:
        for e in [Q(1,5),Q(3,5),Q(9,10)]:
            rp,ra = 1/(1+e),1/(1-e)
            Ap,Aa = 1-2*x/rp,1-2*x/ra
            L2 = (Aa-Ap)/(Ap/rp**2-Aa/ra**2)
            E2 = Ap*(1+L2/rp**2)
            for i in range(-15,16):
                z = Q(i,16)  # cos(chi)
                r = 1/(1+e*z)
                dr2 = e**2*(1-z**2)*r**4
                rad = E2-(1-2*x/r)*(1+L2/r**2)
                checked(rad > 0 and L2*dr2/r**4/rad==1/(1-x*(6+2*e*z)), 'turning identity')
                count += 1
    print('Exact rational turning-point checks:',count)

def excess(x,e,gamma=1.,n=1024):
    """Exact angular excess in the comparison family H=N**(-gamma).
    x=m/p. Subtract 1 pointwise without losing the small Mercury signal.
    """
    if not (x>0 and 0 <= e < 1 and x*(6+2*e)<1):
        raise ValueError('Require a stable bound orbit or its circular limit')
    def term(i):
        v = e*cos(2*pi*i/n)
        return expm1(0.5*((1-gamma)*log1p(-2*x*(1+v))-log1p(-x*(6+2*v))))
    return (2*pi/n)*fsum(term(i) for i in range(n))

def binet(x,e,n):
    # Independent integration of y''+y=1-(3+e**2)x+3xy**2, y=p/r.
    # Locate the 2nd periapsis with a fractional fourth-order RK step.
    def accel(y):
        return (1-y)+x*(3*y*y-3-e*e)
    def step(y,v,h):
        k1 = accel(y)
        k2 = accel(y+h*v/2)
        k3 = accel(y+h*v/2+h*h*k1/4)
        k4 = accel(y+h*v+h*h*k2/2)
        return y+h*v+h*h*(k1+k2+k3)/6, v+h*(k1+2*k2+2*k3+k4)/6
    h = 2*pi/n
    y, v = 1+e, 0.
    for i in range(n*4):
        yp,vp = step(y,v,h)
        if v>0 and vp<=0:
            lo,hi=0.,h
            for _ in range(50):
                mid = (lo+hi)/2
                if step(y,v,mid)[1]>0:
                    lo=mid
                else:
                    hi=mid
            return (i-n)*h+(lo+hi)/2
        y,v=yp,vp
    raise ArithmeticError('no return in test window')

def run():
    hopf()
    turning_test()
    x_mer=M_SUN/(A_MER*(1-E_MER**2))
    x_s2=M_S2/(A_S2*(1-E_S2**2))
    print('Mercury  p (m) = %.6f  orbital period (days) = %.8f' % (A_MER*(1-E_MER**2), T_DAYS))
    for name,x,e,unit,scale in [('Mercury',x_mer,E_MER,'arcsec/Julian century',AS*ORBIT_CY),
                               ('S2',x_s2,E_S2,'arcmin/radial period',AS/60),
                               ('Synthetic',.052,.65,'rad/radial period',1)]:
        exact=excess(x,e)
        numeric=binet(x,e,16000)
        checked(abs(exact-numeric)<2e-11,'Binet vs quadrature')
        print(name,'m/p = %.12g  1st order = %.13g  model integral = %.13g  %s' % (x,6*pi*x*scale,exact*scale,unit))
        print('  quadrature vs Binet absolute difference (rad) = %.2g' % abs(exact-numeric))
    print('Mercury 1st order per orbit (arcsec) = %.9f' % (6*pi*x_mer*AS))
    print('Comparison models at the same Mercury elements')
    for gamma in [-2,0,1,2]:
        first=2*pi*(2+gamma)*x_mer
        exact=excess(x_mer,E_MER,gamma)
        checked(abs(first-exact)<350*x_mer**2,'weak field limit')
        print('  gamma = %2d : first order = %11.7f   integral = %11.7f arcsec/cy' % (gamma,first*AS*ORBIT_CY,exact*AS*ORBIT_CY))
    # Counterexample N=1-m/r, H=1: Kepler only at leading order.
    # Factoring the turning roots from the quartic gives dphi/dchi =
    # (1-x*(1+v))/sqrt(1+D), with v=e*cos(chi) and D as below.
    # Use m**2/L**2 from the two turning points, p=1.
    x,e=x_mer,E_MER
    # Linear potential term + the squared-clock correction in the first integral.
    m2_over_L2=x*(1-(3+e*e)*x+2*(1+e*e)*x*x)/(1-x)
    def test_term(i):
        v=e*cos(2*pi*i/1024)
        D=-x*(6+2*v)+x*x*((1+v)**2+2*(1+v)+3+e*e)+m2_over_L2
        return expm1(0.5*(2*log1p(-x*(1+v))-log1p(D)))
    delta=2*pi*fsum(test_term(i) for i in range(1024))/1024
    checked(isclose(delta,3*pi*x,rel_tol=1.e-6),'clock counterexample')
    print('Conserved support alone, N=1-m/r, H=1: %.6f arcsec/cy' % (delta*AS*ORBIT_CY))
    print('All checks passed. The century conversion uses a nominal Kepler period.')
if __name__=='__main__':
    run()
