"""Independent finite checks for What survives a change of origin?
All linear algebra is over the rationals. Requires Python >=3.10 and SymPy.
"""
from itertools import product
from math import gcd, lcm, prod
from functools import cache
from sympy import Matrix, eye, zeros, ZZ, Rational
from sympy.matrices.normalforms import smith_normal_form

@cache
def divisors(n):
    return tuple(i for i in range(1,n+1) if n%i==0)
def primes(n):
    return [q for q in divisors(n) if len(divisors(q))==2]
def maximal(n):
    return [n//q for q in primes(n)]
def prime(n):
    return len(divisors(n))==2
def power(n):
    return len(primes(n))==1
def expected(n):
    return n//lcm(*divisors(n)[:-1])

def folds(n, ds):
    return [tuple(int(i%d==r) for i in range(n)) for d in set(ds)|{1} for r in range(d)]
def D(z,k=1):
    return tuple(x-z[(i-k)%len(z)] for i,x in enumerate(z))
def moment(z):
    return sum(i*x for i,x in enumerate(z))%len(z)
def solve(z):
    # solve D y = z with total zero, over Q
    assert sum(z)==0
    u=[];t=0
    for x in z:
        t+=x;u.append(t)
    y=tuple(x-Rational(sum(u),len(u)) for x in u)
    assert D(y)==z
    return y

def index(rows,k=1, smith=False):
    """Determinant on the exact rational kernel agrees with the index
    on the full integer kernel. Smith form is used only when the basis
    is checked to span the integer lattice by exhibiting a unit minor."""
    A=Matrix(rows)
    L=A.nullspace()
    if not L:return 0,1,()
    B=Matrix.hstack(*L)
    piv=tuple(B.T.rref()[1])
    U=B[list(piv),:]
    V=Matrix.hstack(*(Matrix(D(tuple(x),k)) for x in L))
    T=U.inv()*V[list(piv),:]
    assert B*T==V
    # rational nullspace basis can be used for determinants, with no
    # assumptions about saturation. The action is square and injective.
    d=abs(T.det())
    assert d.is_Integer and d>0
    invs=()
    if smith:
        assert all(x.is_Integer for x in B) and abs(U.det())==1
        H=smith_normal_form(T,domain=ZZ)
        invs=tuple(abs(int(x)) for x in H.diagonal() if abs(x)>1)
    return B.cols,int(d),invs

def exact_folds(N=24):
    ct=0
    for n in range(2,N+1):
        ds=divisors(n)[1:-1]
        for mask in product([0,1],repeat=len(ds)):
            chosen=set(x for x,on in zip(ds,mask) if on)|{1}
            m=lcm(*chosen)
            A=folds(n,chosen)
            rank,h,_=index(A)
            assert h==n//m
            for r in range(0,n,m):
                z=tuple(int(i==r)-int(i==0) for i in range(n))
                assert moment(z)==r and all(sum(x*y for x,y in zip(z,row))==0 for row in A)
                u=solve(z)
                assert all(x.is_Integer for x in u)==(r==0)
                assert lcm(*(int(x.q) for x in u))==n//gcd(n,r)
            ct+=1
    print('All proper divisor families with total through length',N,':',ct)
    for n in range(2,65):
        r,h,inv=index(folds(n,maximal(n)),smith=True)
        assert r==sum(gcd(j,n)==1 for j in range(n))
        assert h==expected(n)
        assert inv==((h,) if h>1 else ())
        assert h==(primes(n)[0] if power(n) else 1)
        assert h==lcm(*range(1,n+1))//lcm(*range(1,n))
        # A nonzero invisible difference on the final level.
        z=(1,)+(0,)*(n-1)
        for q in primes(n):z=D(z,n//q)
        assert any(z)
        assert all(sum(z[i::d])==0 for d in divisors(n)[:-1] for i in range(d))
    print('Complete proper readings, exact Smith forms, lengths 2 to 64 passed.')

def contact(a,n):
    b=a*n
    A=folds(b,[a*d for d in divisors(n)[:-1]])
    r,h,inv=index(A,a,True)
    _,one,inv1=index(A,1,True)
    assert one==expected(n)
    assert h==one**a
    assert inv==inv1*a
    return h

def cyclic(x):
    return [x[i:]+x[:i] for i in range(len(x))]
def rank(rows):
    # Exact integer row operations. Normalize to keep the entries short.
    basis={}
    for row in rows:
        t=list(row)
        for i in range(len(t)):
            v=t[i]
            if not v:continue
            if i not in basis:
                c=gcd(*t)
                basis[i]=[a//c for a in t]
                break
            b=basis[i]
            t=[b[i]*a-v*w for a,w in zip(t,b)]
    return len(basis)
def test_patterns(N=14):
    total=0
    print('n | nonconstant | recover alone | separate positions but fail with all proper counts')
    for n in range(2,N+1):
        count=ok=fail=0
        base=folds(n,maximal(n))
        # Test directly. No spectral factorization enters the rank calculation.
        for a in product((0,1),repeat=n):
            if sum(a) in (0,n):continue
            count+=1
            B=cyclic(a)
            if rank(B)==n:ok+=1
            elif len(set(B))==n and rank(base+B)<n:fail+=1
        assert (ok==count)==prime(n)
        assert (fail==0)==(power(n) or (len(primes(n))==2 and prod(primes(n))==n))
        total+=count
        print(n,count,ok,fail,sep=' | ')
    print('Total nonconstant patterns:',total)
    for n in range(2,121):
        if len(primes(n))<2:continue
        p,q=primes(n)[:2]
        if p*q==n:continue
        H=set(range(0,n,n//p))
        K=set(range(1,n,n//q))
        assert H.isdisjoint(K)
        a=tuple(int(i in H|K) for i in range(n))
        assert len(set(cyclic(a)))==n
        for shift in cyclic(a):
            # Each row is the sum of one row of each of two proper readings.
            assert any(all(shift[i]==int(i%(n//p)==s)+int(i%(n//q)==t)
                           for i in range(n))
                       for s in range(n//p) for t in range(n//q))
    print('Mixed-prime witnesses on applicable lengths through 120 passed.')

def small_census():
    tested=0
    for n in range(2,12):
        nrows=maximal(n)
        for z in product((-1,0,1),repeat=n):
            if not all(sum(z[i::d])==0 for d in nrows for i in range(d)):continue
            y=solve(z)
            assert all(sum(y[i::d])==0 for d in nrows for i in range(d))
            assert lcm(*(int(j.q) for j in y))==n//gcd(n,moment(z))
            for t in cyclic(z): assert moment(t)==moment(z)
            tested+=1
    print('All hidden ternary differences at lengths 2 to 11:',tested)
    assert D((1,1,0,-1,-1,0))==(1,0,-1,-1,0,1)
    assert D((1,1,-1,-1))==(2,0,-2,0)
    assert moment((1,0,-1,0))==2
    assert moment((1,0,-1,-1,0,1))==0
if __name__=='__main__':
    exact_folds()
    for a in (1,2,3,4,5):
        print('Return to each coarse mark. a =',a,', indices for ratios 2..12:',[contact(a,n) for n in range(2,13)])
    small_census()
    test_patterns()
    print('All exact checks passed.')
