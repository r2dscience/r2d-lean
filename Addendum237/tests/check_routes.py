"""Reproduce the two-mark test and the radial-to-angular comparison.

Python 3.10 or newer with SymPy. All checks use exact arithmetic.
"""
import sympy as sp


def equal(a, b=0):
    diff = sp.cancel(sp.expand(a-b))
    if diff != 0 and sp.simplify(diff) != 0:
        raise AssertionError(diff)


def marks():
    A, B, C = sp.symbols("A B C")
    contrast = sp.Matrix([1, -2, 1])
    rows = sp.Matrix([[C+B,A,0],[0,C,A+B]])
    zeros = sp.solve(list(rows*contrast), (A,C), dict=True)
    if zeros != [{A:B, C:B}]:
        raise AssertionError(zeros)
    # Solve the raw split equations directly through 10 marks, without
    # assuming the weights of the two parts agree or that they are affine.
    N = 10
    u,v = sp.symbols("u:11"),sp.symbols("v:11")
    eqs = [u[b]+v[s-b]-u[0]-v[s] for s in range(1,N+1) for b in range(1,s+1)]
    for k in (0,1):
        extra = [v[1]-2*u[0],u[1]-2*v[0]] if k == 1 else [u[0],v[0]]
        M,_ = sp.linear_eq_to_matrix(eqs+extra, u+v)
        target = sp.Matrix([i+k for i in range(11)]*2)
        if M.rank()!=21 or M*target != sp.zeros(M.rows,1):
            raise AssertionError((k,M.rank()))
    print("PASS  Two-mark kernel and independent raw editing tables through 10 marks.")


def change_weights():
    j,a,b = sp.symbols("j alpha beta",positive=True)
    c = b/(a+b)
    mean = (a*a+4*a*b+b*b)/(b*b-a*a)
    drift = (a*(j+1)*(j+c)-b*(j-1)*(j-1+c))/(2*j)
    equal(drift,-(b-a)*(j-mean)/2)
    z = sp.Symbol("z",positive=True)
    Z = (1+z)/(1-z)**3
    equal(mean.subs(a,b*z),1+z*sp.diff(Z,z)/Z)
    equal(sp.limit(((1-z)/(2*sp.sqrt(z)))*mean.subs(a,b*z), z,1),sp.Rational(3,2))
    print("PASS  Alternative exact affine mode, equilibrium mean and limiting node 3a/2.")


def continuum():
    r, a = sp.symbols("r a",positive=True)
    f,h,rho,R = [sp.Function(s)(r) for s in ('f','h','rho','R')]
    w = r*r*rho**2
    ell = sp.Symbol("ell",integer=True,nonnegative=True)
    def A(l,F):
        return -(w*h*F.diff(r)).diff(r)/w+l*(l+1)*h*F/r**2
    def B(F):
        return -h*F.diff(r)
    y = B(f)
    equal(A(1,y)-B(A(0,f)), -h.diff(r)*y.diff(r)+2*h*sp.log(rho).diff(r,2)*y)
    lifted = (rho/h*A(ell,R/rho)).subs({rho:sp.exp(-r/a),h:1}).doit()
    target = -(r*r*R.diff(r)).diff(r)/r**2 + (ell*(ell+1)/r**2-2/(a*r)+1/a**2)*R
    equal(lifted,target)
    print("PASS  Two-route identity with arbitrary ground profile and angular operator after calibration.")


def paired_states():
    x = sp.Symbol("x", positive=True)
    for n in range(2,13):
        s = sp.assoc_laguerre(n-1,1,x)
        p = sp.assoc_laguerre(n-2,3,x)
        # x = 2r/(na). Differentiate exp((n-1)x/2) L_(n-1)^1(x).
        left = sp.diff(s,x)+sp.Rational(n-1,2)*s
        right = x*p
        scale = sp.expand(left).coeff(x,1)/sp.expand(right).coeff(x,1)
        if scale==0:
            raise AssertionError(n)
        equal(left,scale*right)
    print("PASS  Ground-relative s-to-p derivative for shells 2 through 12.")


if __name__ == "__main__":
    marks()
    change_weights()
    continuum()
    paired_states()
