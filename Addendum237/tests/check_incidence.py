#!/usr/bin/env python3
"""Reproduce discrete angular and radial incidence checks.

Run with Python 3.10+ and SymPy 1.12+:
    python check_incidence.py

s = total marks, b = positive marks, ell = angular degree, n = principal
index, k = n - ell - 1, t = s - ell, beta = 2 ell + 2. These checks
cover examples and polynomial identities. They do not establish a physical
identification. No network, data files or random numbers are used.
"""
from math import asinh, comb as C, exp, expm1, factorial, prod

import sympy as sp


def require(condition, case):
    if not condition:
        raise AssertionError(case)


def H(ell, s, b):
    """Signed contrast of the s+1 splits. Outside the triangle it is zero."""
    if not 0 <= b <= s or s < ell:
        return 0
    return sum((-1)**j * C(ell, j) * C(b, j) * C(s-b, ell-j)
               for j in range(ell+1))


def check_splits():
    splits = orders = 0
    for s in range(18):
        for ell in range(s+1):
            h = [H(ell, s, b) for b in range(s+1)]
            require(sum(v*v for v in h) == C(2*ell, ell)*C(s+ell+1, 2*ell+1),
                    ("norm", s, ell))
            for j in range(ell+1):
                moment = sum(C(b, j)*v for b, v in enumerate(h))
                expected = 0 if j < ell else (-1)**ell*C(s+ell+1, 2*ell+1)
                require(moment == expected, ("angular moment", s, ell, j))
            orders += 1
            for b, v in enumerate(h):
                up = b*H(ell, s-1, b-1) + (s-b)*H(ell, s-1, b)
                down = (b+1)*H(ell, s+1, b+1) + (s-b+1)*H(ell, s+1, b)
                require(up == (s-ell)*v, ("lift", s, ell, b))
                require(down == (s+ell+2)*v, ("adjoint", s, ell, b))
                if s == ell:
                    require(v == (-1)**b*C(ell, b), ("seed", ell, b))
                    if b < ell:
                        require((b+1)*h[b+1]+(ell-b)*v == 0, ("kernel", ell, b))
                if ell == 2:
                    require(4*v == 3*(s-2*b)**2-s*(s+2), ("quadrupole", s, b))
                splits += 1
    print(f"PASS  Angular norms and moments: {orders} orders. Lift and adjoint: {splits} splits.")


def binomial_poly(t, j):
    return prod(t-i for i in range(j))/sp.Integer(factorial(j))


def check_radial_polynomials():
    """Exact recurrence, lower moment cancellation and scaled polynomial limit."""
    t, c, z, x = sp.symbols("t c z x")
    total = 0
    for ell in range(4):
        beta = 2*ell+2
        for k in range(6):
            # P = c^k M_k(t; beta,c), clearing the c denominators.
            coef = [sp.Rational(C(k,j), C(beta+j-1,j)) for j in range(k+1)]
            P = sum(coef[j]*binomial_poly(t, j)*(c-1)**j*c**(k-j)
                    for j in range(k+1))
            residual = (c*(t+beta)*(P.subs(t, t+1)-P)
                        + t*(P.subs(t, t-1)-P) + k*(1-c)*P)
            require(sp.Poly(residual, t, c).is_zero, ("recurrence", ell, k))
            # Sum w_t (cz)^t M_k and clear (1-cz)^(beta+k).
            numerator = sum(coef[j]*C(beta+j-1,j)*((c-1)*z)**j*(1-c*z)**(k-j)
                            for j in range(k+1))
            require(sp.Poly(numerator-(1-z)**k, c, z).is_zero, ("moments", ell, k))
            # c=1-h, t=x/h. Each (-h)^j binom(x/h,j) equals
            # (-1)^j prod_{i=0}^{j-1}(x-i h)/j!, continuous at h=0.
            h = sp.Symbol("h")
            regular = sp.cancel(P.subs({c: 1-h, t: x/h}))
            limit = regular.subs(h, 0)  # the cleared factor c^k tends to 1
            reference = sp.assoc_laguerre(k, beta-1, x)/C(beta+k-1, k)
            require(sp.Poly(limit-reference, x).is_zero, ("Laguerre", ell, k))
            total += 1
    print(f"PASS  Exact radial recurrence, generating identity and Laguerre limit: {total} cases.")


def check_cross_shell():
    """Exact infinite overlap, without truncating the radial sum.

    u=exp(-eta_n), v=exp(-eta_m), z=uv. For d >= 0 and w_t=binom(t+beta-1,t),
      sum_t w_t z^t binom(t,d) = binom(beta+d-1,d) z^d/(1-z)^(beta+d).
    Apply z d/dz + beta/2 to insert the degree weight s+1=t+beta/2.
    In products of binomial tests choose two subsets of sizes i,j whose
    intersection has size a. Their union of size d=i+j-a gives the test
    binom(t,d), with binom(d,i) binom(i,a) ways to specify both subsets.
    """
    u, v = sp.symbols("u v")
    z = u*v
    cases = 0
    for n in range(1, 5):
        for m in range(n+1, 6):
            # n sinh(eta_n) = m sinh(eta_m), cleared of 2uv.
            law = sp.Poly(n*v*(1-u*u)-m*u*(1-v*v), u, v, domain=sp.QQ)
            for ell in range(n):
                beta, k, p = 2*ell+2, n-ell-1, m-ell-1
                # Clear the overlap denominator u^(2k) v^(2p) (1-z)^(beta+k+p+1).
                num = 0
                for i in range(k+1):
                    A = sp.Rational(C(k,i), C(beta+i-1,i))*(u*u-1)**i*u**(2*(k-i))
                    for j in range(p+1):
                        B = sp.Rational(C(p,j), C(beta+j-1,j))*(v*v-1)**j*v**(2*(p-j))
                        for a in range(min(i,j)+1):
                            d = i+j-a
                            num += (A*B*C(d,i)*C(i,a)*C(beta+d-1,d)
                                    * z**d*(d+(beta//2)*(1+z))*(1-z)**(k+p-d))
                poly = sp.Poly(num, u, v, domain=sp.QQ)
                quotient, remainder = poly.div(law)
                require(not poly.is_zero and remainder.is_zero, ("overlap", n,m,ell))
                if ell == n-1 and m == n+1:
                    # At adjacent orders division leaves a nonzero monomial.
                    require(len(quotient.terms()) == 1, ("adjacent necessity", n))
                cases += 1
    print(f"PASS  Exact degree-weighted infinite overlaps: {cases} cases, including 4 adjacent tests.")


def check_continuum():
    """Full scaled axial amplitude along b/s=1/4, s=4j, in units a=1.

    At r=delta(s+1) fixed, multiply H_ell by ell! delta^ell. Then the
    limiting factor is r^ell P_ell(1/2), with the radial Meixner factor
    normalized to 1 at t=0 before multiplying by its exponential envelope.
    """
    q, r = sp.Rational(1,4), sp.Rational(7,2)
    orders = [(n, ell) for n in range(1,6) for ell in range(n)]
    limits = {}
    for n, ell in orders:
        k = n-ell-1
        limits[n,ell] = float(r**ell*sp.legendre(ell, 1-2*q)*sp.exp(-r/n)
                              *sp.assoc_laguerre(k,2*ell+1,2*r/n)/C(k+2*ell+1,k))
    errors = []
    for s in (400, 4000, 40000):
        delta = float(r)/(s+1)
        err = 0.
        for n,ell in orders:
            t, k, beta = s-ell, n-ell-1, 2*ell+2
            eta = asinh(delta/n)
            M = sum(C(k,j)*C(t,j)*(-expm1(2*eta))**j/C(beta+j-1,j)
                    for j in range(k+1))
            value = factorial(ell)*delta**ell*H(ell,s,s//4)*exp(-eta*t)*M
            target = limits[n,ell]
            err = max(err, abs(value-target)/(1+abs(target)))
        errors.append(err)
    require(all(b < a/8 for a,b in zip(errors, errors[1:])), ("mesh", errors))
    print("PASS  Full amplitude, 15 states at s=400,4000,40000. Max |error|/(1+|target|):",
          ", ".join(f"{x:.3g}" for x in errors))


if __name__ == "__main__":
    check_splits()
    check_radial_polynomials()
    check_cross_shell()
    check_continuum()
