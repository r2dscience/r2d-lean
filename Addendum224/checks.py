"""Finite arithmetic checks. Only Python's standard library is used."""
from fractions import Fraction as F
from math import gcd
from itertools import product
import csv
from pathlib import Path

records=[]
def log(test,number):
    records.append([test,number])
    print(f'{number} {test}')

def rows():
    counts=coherent=0
    for a,b,c,d in product(range(1,11), repeat=4):
        x=gcd(a,b)
        y=gcd(c,d)
        h=abs(a*d-b*c)
        consistent=(a//x,b//x)==(c//y,d//y)
        assert consistent==(h==0)
        assert consistent==(F(a,b)==F(c,d))
        n=max(1,(h-y)//x+1)
        assert n*x+y>h
        assert (gcd(n*a+c,n*b+d)==n*x+y)==consistent
        for j in range(1,11):
            assert h % gcd(j*a+c,j*b+d)==0
        counts+=1
        coherent+=int(consistent)
    log('two-row comparisons',counts)
    log('comparisons admitting a common calibration',coherent)
    assert gcd(2,4)==2 and gcd(3,5)==1

def rates():
    factors=sorted({F(i,j) for i,j in product(range(1,7),repeat=2)})
    total=ok=0
    for a,b,c in product(factors,repeat=3):
        via=(a*b==c)
        cycle=(a*b*(1/c)==1)
        u,v,w=c,b,F(1)
        fits=u/v==a and v/w==b and u/w==c
        assert via==cycle==fits
        total+=1
        ok+=int(via)
    log('rational clock triangles with reversed edges',total)
    log('triangles admitting one common calibration',ok)

def directed():
    total=ok=0
    for a,b,d,e in product(range(1,11),repeat=4):
        u,v=F(a,b),F(d,e)
        z=b*e
        assert (u*z,v*z)==(a*e,b*d)
        assert (u*(b*d),v*(a*e))==(a*d,a*d)
        assert (z==a*d)==(u*v==1)
        total+=1
        ok+=int(z==a*d)
    log('whole-count exchange tests',total)
    log('tests preserving the original balanced count',ok)
    for A,B,C,result in [(F(3),F(3,4),F(3,2),True),(F(3),F(1),F(3,2),False),
                          (F(2),F(1,2),F(3,2),False)]:
        assert (A*B==C*C)==((A/C)*(B/C)==1)==result

def witnesses():
    total=equal=0
    for p,q,m,n in product(range(1,13),repeat=4):
        k=n
        r=F(m*p,n)
        u,v=k*m*p/r,k*m*q*r
        assert (u,v)==(n*n,m*m*p*q)
        assert (min(u,v)>=k*n)==(n*n<=m*m*p*q)
        assert (max(u,v)<=k*n)==(n*n>=m*m*p*q)
        total+=1
        equal+=int(u==v)
    log('lower and upper duration comparisons',total)
    log('exact matches',equal)
    assert 1414**2<2*1000**2<1415**2

def finite_grids():
    # Compare finite sets of reciprocal factors truncated at symmetric powers.
    count=0
    for p,q in product(range(1,11),repeat=2):
        last=(0,max(p,q))
        for n in range(7):
            rvalues={F(2)**j*F(3)**k for j,k in product(range(-n,n+1),repeat=2)}
            L=max(min(p/r,q*r) for r in rvalues)
            U=min(max(p/r,q*r) for r in rvalues)
            assert L*U==p*q and last[0]<=L<=U<=last[1]
            last=L,U
            count+=1
    log('finite reference sets on integer count pairs',count)
    rvalues=[F(2)**j for j in range(-10,11)]
    assert max(min(2/r,r) for r in rvalues)==1
    assert min(max(2/r,r) for r in rvalues)==2
    assert min((2/r+r)/2 for r in rvalues)==F(3,2)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    rows()
    rates()
    directed()
    witnesses()
    finite_grids()
    out=Path(__file__).resolve().parent/'verification'/'checks.csv'
    out.parent.mkdir(exist_ok=True)
    with out.open('w',encoding='utf-8',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(['test','count'])
        writer.writerows(records)
