"""Verify the doublet comparison and its node derivative in exact arithmetic.

Run with Python 3.10+ and SymPy. The coordinate is x=r/a. The functions are
relative to the 1s envelope exp(-x), hence the measure w=x^2 exp(-2x).
The analytic argument uses isolated, simple radial eigenvalues within each
fixed angular sector. These checks verify the algebra and integrals. They
do not establish the functional-analytic perturbation hypotheses.
"""
import sympy as sp

x = sp.Symbol("x", positive=True)
w = x**2*sp.exp(-2*x)
Q = sp.Rational


def equal(left, right=0):
    diff = sp.simplify(left-right)
    if diff != 0:
        raise AssertionError(diff)


def A(ell, h, f):
    return -sp.diff(w*h*sp.diff(f, x), x)/w + ell*(ell+1)*h*f/x**2


def integral(f, end=sp.oo):
    # Expanding first keeps every integration a polynomial times an exponential.
    return sp.simplify(sp.integrate(sp.expand(f), (x, 0, end)))


def form_derivative(ell, f, perturbation):
    density = sp.diff(f, x)**2 + ell*(ell+1)*f**2/x**2
    return sp.cancel(integral(w*perturbation*density)/integral(w*f**2))


def check_sectors():
    # For arbitrary h,u, applying -h d/dx to the s-sector residual gives
    # the p-sector residual plus h' y', where y=-h u'.
    h = sp.Function("h")(x)
    f = sp.Function("f")(x)
    lam = sp.Symbol("lambda", real=True)
    y = -h*sp.diff(f, x)
    equal(A(0, h, sp.S.One))
    equal(A(1, h, y) - lam*y + sp.diff(h, x)*sp.diff(y, x),
          -h*sp.diff(A(0, h, f)-lam*f, x))
    u = (1-x/2)*sp.exp(x/2)
    v = x*sp.exp(x/2)
    equal(A(0, 1, u), Q(3,4)*u)
    equal(A(1, 1, v), Q(3,4)*v)
    equal(-sp.diff(u, x), v/4)
    equal(integral(w*u))
    equal(integral(w*u**2), 2)
    equal(integral(w*v**2), 24)
    equal(u.subs(x, 2))
    f0 = 1-2*x/3
    equal(A(0, x, f0), 2*f0)
    equal(f0.subs(x, Q(3,2)))
    equal(integral(w*f0))
    # At h=x the regular p solution near zero has power r with r(r+2)=2.
    r = sp.sqrt(3)-1
    equal(A(1, x, x**r), 2*r*x**r)
    print("PASS  General sector identity and exact eigenfunctions at h=1 and h=x.")
    return u, v


def check_tangent(u, v):
    # h=1+epsilon exp(-x)+theta exp(-2x). The first variation of the
    # stationary weight is zero. Work in each angular sector separately.
    columns = []
    for t, target in [(1,(Q(3,128),Q(7,128))), (2,(Q(1,324),Q(13,972)))]:
        col = [form_derivative(ell, f, sp.exp(-t*x)) for ell,f in enumerate((u,v))]
        for val, expected in zip(col,target):
            equal(val,expected)
        columns.append(col)
    d1, d2 = [ds-dp for ds,dp in columns]
    equal(d1,-Q(1,32))
    equal(d2,-Q(5,486))
    theta_prime = -d1/d2
    equal(theta_prime,-Q(243,80))
    p = sp.exp(-x) + theta_prime*sp.exp(-2*x)
    shift = columns[0][0] + theta_prime*columns[1][0]
    equal(shift,Q(9,640))
    for ell,f in enumerate((u,v)):
        equal(form_derivative(ell, f, p),shift)
    print(f"PASS  Splitting derivatives {d1} and {d2}. Tangent {theta_prime}, common shift {shift}.")
    return p, shift


def check_node(u, p, shift):
    # U is the derivative of the eigenfunction along the doublet curve.
    # Integral of the variation against u minus U times the base equation
    # yields a boundary contribution +w(2) u'(2) U(2), since u(2)=0.
    U = sp.Function("U")(x)
    du = sp.diff(u,x)
    W = w*(U*du-u*sp.diff(U,x)-u*p*du)
    lhs = w*(u*(A(0,1,U)+A(0,p,u)-shift*u)-U*A(0,1,u))
    equal(lhs,sp.diff(W,x)+w*(p*du**2-shift*u**2))
    equal(W.subs(x,2),(w*U*du).subs(x,2))
    # W(0)=0 for bounded regular U and U'. Differentiate u_e(x_e)=0.
    den = (w*du**2).subs(x,2)
    equal(den,sp.exp(-2))
    dx = integral(w*(p*du**2-shift*u**2),2)/den
    z = sp.Symbol("z")
    q = 63-515*z+690*z**2
    equal(dx,q.subs(z,sp.exp(-2))/320)
    # exp(2)>sum_{k=0}^4 2^k/k!=7. Thus 1/7-exp(-2)>0.
    equal(sum(2**k/sp.factorial(k) for k in range(5)),7)
    d = sp.Symbol("d", positive=True)
    coeffs = sp.Poly(q.subs(z,Q(1,7)-d),d).all_coeffs()
    if not all(c > 0 for c in coeffs):
        raise AssertionError(coeffs)
    print(f"PASS  Wronskian and moving node. dx/depsilon=(63-515e^(-2)+690e^(-4))/320 = {dx.evalf(15)} > 0.")


if __name__ == "__main__":
    u,v = check_sectors()
    p,shift = check_tangent(u,v)
    check_node(u,p,shift)
