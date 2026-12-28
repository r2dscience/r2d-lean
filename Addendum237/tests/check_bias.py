"""Exact checks for direction-dependent replacement on the infinite split graph.

Run with Python 3.10+ and SymPy. All graph entries are rational. The bound
states use exact quadratic arithmetic, with no finite matrix truncation.
Finite tests supplement the mathematical derivation of the shell spectrum.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb

import sympy as sp


def check(ok, context):
    if not ok:
        raise AssertionError(context)


def identities():
    # Positive rates are a^2 and b^2. A,B denote incident sums of amplitudes.
    a, b, j, A, B, f, h, w, q = sp.symbols("a b j A B f h w q", positive=True)
    g = (b*b-a*a)/(2*a*b)
    # Weight w is (alpha/beta)^(j-1). A link may have arbitrary traffic h.
    flux_up = 2*j*w * h*a*a/(2*j)
    flux_dn = 2*(j+1)*w*(a/b)**2 * h*b*b/(2*(j+1))
    check(sp.cancel(flux_up-flux_dn) == 0, "detailed balance")
    transformed = (a*a*(A*b/a-(j+1)*f)+b*b*(B*a/b-(j-1)*f))/(2*j)
    target = a*b*((A+B)/(2*j)+g*f/j)-(a*a+b*b)*f/2
    check(sp.cancel(transformed-target) == 0, "conjugation")
    # Each level has j splits. Apply (q d/dq + 1)^2 to sum q^(j-1).
    total = 2/(1-q)
    for _ in range(2):
        total = q*sp.diff(total, q)+total
    check(sp.cancel(total-2*(1+q)/(1-q)**3) == 0, "total mass")
    # Geometric series converges for 0<q<1. For q>=1 the positive
    # terms 2*j^2*q^(j-1) do not even approach zero.
    print("PASS  Symbolic balance, conjugation and mass 2(1+q)/(1-q)^3 for 0<q<1.")


def traffic(link, changed):
    return 2 if changed and link == 3 else 1


def edges(j, b, a, d, changed=False):
    """Destination, incidence multiplicity and generator rate for each edge.

    j-1 marks are split as b and j-1-b. The directional rates are a^2,d^2.
    Link i joins levels i and i+1, with the same traffic in both directions.
    """
    for jj, bb, m in [(j+1,b+1,b+1), (j+1,b,j-b),
                      (j-1,b-1,b), (j-1,b,j-1-b)]:
        if m:
            rate = F(m*traffic(min(j,jj),changed)*(a if jj>j else d)**2, 2*j)
            yield jj, bb, m, rate


def check_graph():
    count = altered = 0
    for a, d in [(1,2), (2,3), (1,1), (3,2)]:
        D = lambda j: F(a,d)**(j-1)
        mass = lambda j: 2*j*D(j)**2
        for j in range(1,13):
            for b in range(j):
                base = list(edges(j,b,a,d))
                mod = list(edges(j,b,a,d,True))
                check(sum(m for _,_,m,_ in base) == 2*j, (j,b,"degree"))
                for (jj,bb,m,v0), (_,_,_,v1) in zip(base,mod):
                    for changed,v in [(False,v0), (True,v1)]:
                        rev = next(r for t,c,_,r in edges(jj,bb,a,d,changed)
                                   if (t,c) == (j,b))
                        check(mass(j)*v == mass(jj)*rev, (j,b,jj,bb,"balance"))
                        ratio = D(j)*v/D(jj) / F(a*d*m,2*j)
                        check(ratio == traffic(min(j,jj),changed), "off-diagonal")
                        count += 1
                    if v0 != v1:
                        altered += 1
                diag = -sum(v for _,_,_,v in base)
                check(diag == -F(a*a+d*d,2)+F(d*d-a*a,2*j), "diagonal")
    check(altered > 0, "no perturbation")
    print(f"PASS  {count} directed balance and conjugation checks, {altered} changed entries.")


def add(z, w):
    return z[0]+w[0], z[1]+w[1]


def scale(z, c):
    return z[0]*c, z[1]*c


@lru_cache(None)
def angular(ell, j, b):
    return sum((-1)**i*comb(ell,i)*comb(b,i)*comb(j-1-b,ell-i)
               for i in range(ell+1))


def check_shell(a,d,n,ell):
    # alpha=a^2, beta=d^2. u=exp(-eta_n)>0 obeys u^2=1-2(g/n)u.
    # A pair (p,q) stands for p+q*u, with rational p and q. Reduction
    # modulo the quadratic verifies both roots, including the decaying one.
    g = F(d*d-a*a,2*a*d)
    h = g/n
    k = n-ell-1
    zero, one = (F(0),F(0)), (F(1),F(0))

    def mult(z,w):
        p,q = z
        r,s = w
        return p*r+q*s, p*s+q*r-2*h*q*s

    @lru_cache(None)
    def power(t):
        if t == 0:
            return one
        # u^(-1)=u+2h
        return mult((0,1),power(t-1)) if t>0 else mult((2*h,1),power(t+1))

    @lru_cache(None)
    def radial(t):
        # u^t sum_i binom(k,i) binom(t,i) (1-u^(-2))^i / binom(2ell+1+i,i)
        # and 1-u^(-2)=-2h/u.
        z = zero
        for i in range(min(k,t)+1):
            r = F(comb(k,i)*comb(t,i),comb(2*ell+1+i,i))*(-2*h)**i
            z = add(z,scale(power(t-i),r))
        return z

    def state(j,b):
        if j <= ell:
            return zero
        # Undo D to test the original generator on the full split graph.
        return scale(radial(j-ell-1),angular(ell,j,b)*F(d,a)**(j-1))

    # Lambda_n = cosh(eta_n)=u+h. Generator eigenvalue = ad Lambda_n - shift.
    eig = (a*d*h-F(a*a+d*d,2), F(a*d))
    rows = 0
    for j in range(1,ell+11):
        for b in range(j):
            z = state(j,b)
            lhs = zero
            for jj,bb,_,rate in edges(j,b,a,d):
                lhs = add(lhs,scale(add(state(jj,bb),scale(z,-1)),rate))
            check(lhs == mult(eig,z), (a,d,n,ell,j,b,"eigenvector"))
            rows += 1
    return rows


if __name__ == "__main__":
    identities()
    check_graph()
    cases = [check_shell(a,d,n,ell) for a,d in [(1,2),(2,3)]
             for n in range(1,7) for ell in range(n)]
    print(f"PASS  {len(cases)} bound states, {sum(cases)} exact generator rows through n=6.")
