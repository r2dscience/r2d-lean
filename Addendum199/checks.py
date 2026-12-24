"""Independent count comparisons for Addendum 199 (not a Lean proof).
Integer admission is used in the finite tests; larger counts use log ratios.
No geometric disk/sphere membership test supplies the integer counts.
"""
import itertools
import math
from fractions import Fraction
import numpy as np
from scipy.integrate import quad


def exact_checks():
    checks = 0
    for m in range(1, 6):
        W = {k: math.comb(2*m, m+k) for k in range(-m, m+1)}
        w = W[0]
        for d in (2, 3, 4):
            for R in (1, 2, 3, 5, 10):
                src = [x for x in itertools.product(W, repeat=d)
                       if R*math.prod(W[k] for k in x) >= w**d]
                tgt = {x for x in itertools.product(W, repeat=d-1)
                       if R*math.prod(W[k] for k in x) >= w**(d-1)}
                pos = {x[:-1] for x in src if x[-1] >= 0}
                assert pos == tgt
                outer = {x: max(k for k in range(m+1)
                                if R*math.prod(W[j] for j in x)*W[k] >= w**d)
                         for x in tgt}
                assert len(outer) == len(tgt)
                assert all(x+(k,) in src for x,k in outer.items())
                assert all(k == m or R*math.prod(W[j] for j in x)*W[k+1] < w**d
                           for x,k in outer.items())
                checks += 1
    print('Exact finite projected-set and maximal-continuation tests:', checks)


def reference_checks():
    # Symmetric integer forms; test positive definite via exact principal minors.
    total = isotropic = 0
    for a, c, h in itertools.product((1,2,3), repeat=3):
        for b,p,q in itertools.product((-1,0,1), repeat=3):
            det = a*c*h + 2*b*p*q - a*q*q - c*p*p - h*b*b
            if a*c-b*b <= 0 or det <= 0:
                continue
            total += 1
            diagonal = (a,c,h)
            pair = (Fraction(a+2*b+c,2), Fraction(a+2*p+h,2), Fraction(c+2*q+h,2))
            equal = len(set(diagonal+pair)) == 1
            scalar = a == c == h and b == p == q == 0
            assert equal == scalar
            isotropic += scalar
            Hdet = h*((Fraction(a)-Fraction(p*p,h))*(Fraction(c)-Fraction(q*q,h))-
                      (Fraction(b)-Fraction(p*q,h))**2)
            assert Hdet == det
    print('Exact positive-definite reference and Schur comparisons:', total,
          '; isotropic:', isotropic)


def deficits(m, smax):
    # q(k)>=k^2/(2m), so no omitted k beyond this bound can be admitted.
    n = min(m, math.ceil(math.sqrt(2*m*smax))+3)
    j = np.arange(1, n+1, dtype=float)
    return np.r_[0, np.cumsum(np.log1p((2*j-1)/(m-j+1)))]


def C2(m, s):
    q = deficits(m, s); w = np.ones(len(q), dtype=np.int64)*2; w[0] = 1
    j = np.searchsorted(q, s-q, side='right')
    return int(np.dot(np.where(j>0, 2*j-1, 0), w))/m


def C3(m, s, scale=1):
    q = deficits(m, s); z = deficits(m*scale, s)
    w = np.ones(len(q), dtype=np.int64)*2; w[0] = 1
    idx = np.searchsorted(z, s-q[:,None]-q[None,:], side='right')
    return int(np.sum(np.where(idx>0, 2*idx-1, 0)*w[:,None]*w[None,:]))/m**1.5


def numerical_checks():
    print('m | projected | shell | ratio | stretched shell | stretched ratio | additivity residual')
    for m in (64,256,1024,4096,16384,65536,262144):
        dr=m**(-0.25); p=C2(m,1)
        shell=(C3(m,(1+dr)**2)-C3(m,(1-dr)**2))/(2*dr)
        stretched=(C3(m,(1+dr)**2,4)-C3(m,(1-dr)**2,4))/(2*dr)
        print(f'{m:7d} | {p:.8f} | {shell:.8f} | {p/shell:.8f} | '
              f'{stretched:.8f} | {p/stretched:.8f} | {C2(m,2)-2*p:.8f}')
    assert abs(p/math.pi-1)<.001 and abs(p/shell-.25)<.001
    assert abs(p/stretched-.125)<.001


def cycle_checks():
    print('N | exact variance | Parseval residual | zeta4 estimate')
    for N in (3,5,31,127,511,2047):
        M=(N-1)//2
        a=Fraction(2*sum(j*j for j in range(1,M+1)),N**3)
        b=Fraction(2*sum(j**4 for j in range(1,M+1)),N**5)
        var=b-a*a
        assert var == Fraction((N*N-1)*(N*N-4),180*N**4)
        t=np.arange(-M,M+1)/N
        coeff=np.fft.fft(t*t)/N
        pv=np.sum(abs(coeff[1:])**2)
        residual=abs(float(var)-pv)
        assert residual<1e-12
        print(f'{N:4d} | {float(var):.12f} | {residual:.3g} | {2*math.pi**4*pv:.10f}')
    thermal=quad(lambda x:x**3/math.expm1(x),0,100,epsabs=1e-11,epsrel=1e-11)[0]
    exact=math.pi**4/15
    print(f'Thermal integral {thermal:.14f}; pi^4/15 {exact:.14f}')
    assert abs(thermal-exact)<1e-10


if __name__ == '__main__':
    exact_checks()
    reference_checks()
    numerical_checks()
    cycle_checks()
