"""Exact finite checks for R²D Addendum 206, π Before Geometry.

Run with Python 3.10+ and only the standard library. No circle constant,
angle functions, real roots, or floating-point tests enter the bounds.
"""
from fractions import Fraction as F
from itertools import product
from functools import cmp_to_key


def add(u, v):
    return (u[0]+v[0], u[1]+v[1])


def inv(v):
    return (-v[0], -v[1])


def J(v):
    return (-v[1], v[0])


def dot(u, v):
    return u[0]*v[0]+u[1]*v[1]


def det(u, v):
    return u[0]*v[1]-u[1]*v[0]


def score(x, y=(2, 1)):
    d, w = dot(x,y), det(x,y)
    total = 2*(d*d+w*w)
    return min(total, max(0, 3*d*d-w*w))


def paired(Q, u, v):
    w = add(u, v)
    X, B = (u,v,inv(w)),(u,v,w)
    return tuple(tuple(tuple(Q(add(x if sign==1 else inv(x),b)) for b in B)
                       for x in X) for sign in (1,-1))


def diff(Q, u, v):
    a,b=paired(Q,u,v)
    return sum(map(sum,a))-sum(map(sum,b))


def defect(Q,u,v):
    return Q(add(u,v))+Q(add(u,inv(v)))-2*Q(u)-2*Q(v)


def tests():
    e,g=(1,0),(0,1)
    grid=list(product(range(-3,4),repeat=2))
    Q=lambda x: 4*x[0]**2+2*x[0]*x[1]+3*x[1]**2
    R=lambda x: (x[0]+x[1])**2+x[0]%2-x[1]%2
    P=lambda x: x[0]**4+3*x[1]**4+2*(x[0]*x[1])**2
    for u,v in product(grid,repeat=2):
        assert score(u,v)==score(v,u)==score(inv(u),v)
        assert score(u,v)+score(J(u),v)==2*dot(u,u)*dot(v,v)
        assert score(u,v)==score(J(u),J(v))
        assert score(u,v)>=0 and R(u)>=0
        assert R(u)+R(J(u))==2*dot(u,u)
        for K in (score,Q,R,P):
            x,y=add(u,u),add(v,v)
            assert diff(K,u,v)==K(x)+K(y)-K(add(x,y))+2*K(add(u,v))-2*K(add(u,inv(v)))
            assert diff(K,u,v)+diff(K,u,inv(v))==-defect(K,x,y)
        assert diff(Q,u,v)==0 and defect(Q,u,v)==0
        assert diff(R,u,v)==0 and defect(R,add(u,u),add(v,v))==0
        assert diff(score,u,v)==-2*defect(score,u,v)
        # Arbitrary fixed weights, averaged over independent cyclic placements.
        if u==(1,1) and v in [e,g]:
            for K in (score,Q,R,P):
                pos,neg=paired(K,u,v)
                for M in (((6,12,12),(12,9,9),(12,9,9)),((1,0,1),(3,1,2),(0,0,5))):
                    pooled=sum(M[i][j]*(pos[(i+a)%3][(j+b)%3]-neg[(i+a)%3][(j+b)%3])
                            for a,b,i,j in product(range(3),repeat=4))
                    assert pooled==sum(map(sum,M))*diff(K,u,v)
    for u in grid:
        for k in range(-5,6):
            assert score((k*u[0],k*u[1]))==k*k*score(u)
    assert R(e)==2 and R((2,0))==4
    assert [score(x) for x in (e,g,(1,1),(-1,1))]==[10,0,20,0]
    assert diff(score,(1,1),e)==20 and defect(score,(1,1),e)==-10
    print('Reversal tables at u=(1,1), v=(1,0)')
    for M in paired(score,(1,1),e):
        print(*M,'total',sum(map(sum,M)))
    print('Reciprocity, mixed identities, parity remainder and placement sums passed.')
    for r,s in grid:
        if not r and not s: continue
        q=r*r+s*s
        a,b=F(r*r-s*s,q),F(2*r*s,q)
        assert a*a+b*b==1 and (a*r+b*s,b*r-a*s)==(r,s)
        for t,f in [(F(3,5),F(4,5)), (F(0),F(1)), (F(-1),F(0))]:
            transformed=a*t+b*f,b*t-a*f
            assert (a*transformed[0]+b*transformed[1],b*transformed[0]-a*transformed[1])==(t,f)
            assert F(1+transformed[0],2)*q==F(1+t,2)*r*r+f*r*s+F(1-t,2)*s*s


def orbit(n):
    """The signed quarter turns of R^k (1,0), 0<=k<=n.
    Each triple is an integer numerator pair and positive denominator.
    """
    x,y,z=1,0,1
    points=[]
    for k in range(n+1):
        assert x*x+y*y==z*z
        if k:
            assert (x%5,y%5)==(3,4)
        # R = A H with H the second-coordinate sign reversal.
        for i in range(4):
            points.append((x,y,z))
            x,y=-y,x
        x,y,z=3*x-4*y,4*x+3*y,5*z
    return points


def fan(n):
    # Sort inside one quadrant with cross products. Other quadrants are copies.
    arc=[p for p in orbit(n) if p[0]>=0 and p[1]>=0]
    arc.sort(key=cmp_to_key(lambda x,y:-det(x,y)))
    assert len(arc)==n+2
    return arc


def areas(n):
    pts=fan(n)
    inner=outer=F(0)
    for p,q in zip(pts,pts[1:]):
        z=p[2]*q[2]
        d=det(p,q)
        assert d>0 and dot(p,q)>=0
        inner+=F(2*d,z)
        outer+=F(4*d,z+dot(p,q))
    return inner,outer


def decimal(x, digits, up=False):
    """Round a nonnegative rational outwards."""
    scale=10**digits
    k,rem=divmod(x.numerator*scale,x.denominator)
    if up and rem:
        k+=1
    return f'{k//scale}.{k%scale:0{digits}}'


if __name__=='__main__':
    tests()
    print('Depth    vertices   lower (down)   upper (up)')
    prev=(F(0),F(5))
    for n in (0,1,2,3,4,6,8,12,16,32,64,128,256,512,1024):
        lo,hi=areas(n)
        assert prev[0]<lo<hi<prev[1]
        print(f'{n:5d} {4*(n+1):10d}   {decimal(lo,9)}    {decimal(hi,9,True)}')
        prev=lo,hi
