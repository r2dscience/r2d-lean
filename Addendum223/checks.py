"""Exact finite checks for the count constructions and sampled bounds."""
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
import csv

def overlap(H, r):
    return sum(min(p/r,q*r) for p,q in H)

def lower(H, grid):
    K=[overlap(H,r) for r in grid]
    value=K[0]+K[-1]
    for l,h,kl,kh in zip(grid,grid[1:],K,K[1:]):
        value+=(h-l)/(h+l)*(kl+kh)
    return value/2

def factor2(grid):
    return max((l+h)**2/(4*l*h) for l,h in zip(grid,grid[1:]))

def project(H, r):
    return [((p/r+q*r)/2,(q*r-p/r)/2) for p,q in H]

def profiles():
    grid=[F(1,4),F(1,2),F(1),F(2),F(4)]
    bound=factor2(grid)
    exact=high=total=0
    for a,b,c,d,e,f in product(range(1,5), repeat=6):
        rows=[(a,b),(c,d),(e,f)]
        H=[(x*x,y*y) for x,y in rows]
        P,Q,D=sum(x*x for x,y in rows),sum(y*y for x,y in rows),sum(x*y for x,y in rows)
        assert P*Q-D*D==sum((u*y-v*x)**2 for (x,y),(u,v) in combinations(rows,2))
        assert sum((x+y)**2 for x,y in rows) == P+Q+2*D
        assert sum((x-y)**2 for x,y in rows) == P+Q-2*D
        peaks={F(x,y) for x,y in rows}
        assert (P*Q==D**2)==(len(peaks)==1)
        assert lower(H,sorted(set(grid)|peaks))==D
        L=lower(H,grid)
        assert L<=D and D*D<=L*L*bound
        assert (L==D)==peaks.issubset(grid)
        t1=project(H,F(1))
        t2=project(H,F(2))
        for (T,X),(T2,X2) in zip(t1,t2):
            assert 4*T2 ==5*T+3*X and 4*X2==5*X+3*T
        for r in grid:
            R=project(H,r)
            K=overlap(H,r)
            U=sum(max(X,0) for T,X in R)
            V=sum(max(-X,0) for T,X in R)
            assert min(P/r,Q*r)-K==2*min(U,V)
            assert K==sum(T-abs(X) for T,X in R)
            assert sum(T for T,X in R)==(P/r+Q*r)/2
            for (p,q),(T,X) in zip(H,R):
                assert T*T-X*X==p*q and T>=0
        total+=1
        exact+=int(D==L)
        high+=int(D*D==L*L*bound)
    assert total==4096
    return [('three matched pairs, four choices per entry',total),
            ('of these, exact on the fixed sample grid',exact),
            ('of these, upper bound attained',high)]

def gap_cases():
    tests=0
    for l,h in combinations([F(x,y) for x,y in [(1,5),(1,4),(1,3),(1,2),(2,3),(1,1),(5,4),(3,2),(2,1),(3,1),(4,1),(5,1)]],2):
        A=[(l*h*h,h),(h*l*l,l)]
        B=[(l*h*h,l),(h*l*l,h)]
        endpoints=[l,h]
        for r in (l/2,l,h,2*h):
            assert overlap(A,r)==overlap(B,r)
            assert tuple(map(sum,zip(*project(A,r))))==tuple(map(sum,zip(*project(B,r))))
        assert overlap(A,(l+h)/2)>overlap(B,(l+h)/2)
        L=lower(A,endpoints)
        assert lower(B,endpoints)==L==2*l*h
        assert factor2(endpoints)*L**2==(l+h)**2*l*h
        tests+=1
    return [('gaps with indistinguishable outer readings and sharp ratio',tests)]

def examples():
    A=[(4,4),(1,1)]
    B=[(4,1),(1,4)]
    grid=[F(1,2),F(2)]
    assert lower(A,grid)==lower(B,grid)==4 and factor2(grid)==F(25,16)
    grid.insert(1,F(1))
    assert lower(A,grid)==5 and lower(B,grid)==4
    assert project(B,F(2))==[(2,0),(F(17,4),F(15,4))]
    for k in range(2,6):
        A=[(k*k,k*k),(1,1)]
        B=[(k*k,1),(1,k*k)]
        # Integral of (k²+1)r - (r+1/r) against dr/r up to the common midpoint.
        # The other half is its reflection on the log scale.
        assert k*k*(1-F(1,k))+(1-k)==(k-1)**2
        for r in [F(i,40) for i in range(1,241)]:
            gap=overlap(A,r)-overlap(B,r)
            assert gap>=0 and (gap>0)==(F(1,k)<r<k)
    return [('laboratory parameter and rational reference pairs',4*240)]

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    results=profiles()+gap_cases()+examples()
    path=Path(__file__).absolute().parent/'verification'/'checks.csv'
    path.parent.mkdir(exist_ok=True)
    with path.open('w',newline='',encoding='utf8') as out:
        writer=csv.writer(out,lineterminator='\n')
        writer.writerow(['check','count'])
        writer.writerows(results)
    for name,n in results:
        print(f"{n} {name}")
