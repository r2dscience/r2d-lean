"""Exact finite checks for The common reference and the factor of four.
Python 3.10+. Standard library. Units for marks here are half a full mark.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

X=(2,-1,-1)
B=(2,1,1)
M4=((10,10,10),(10,10,10),(10,10,10))
M6=((6,12,12),(12,9,9),(12,9,9))
H4=(0,F(1,4),1,F(9,4),4)
H6=(0,F(1,4),1,2,6)


def positions(v,i):
    return v[-i:]+v[:-i] if i else v


def hist(M,x=X,b=B,sign=1):
    # Complete records in the joint comparison, grouped by absolute sum.
    return tuple(sum(M[i][j] for i,j in product(range(3),repeat=2)
                     if abs(sign*x[i]+b[j])==k) for k in range(5))


def mean_score(M,h,x=X,b=B,sign=1):
    cnt=hist(M,x,b,sign)
    return F(sum(c*v for c,v in zip(cnt,h)),sum(cnt))


def check_triples():
    marks=[''.join(t) for t in combinations('1234',2)]
    groups=Counter()
    ordered=0
    for t in product(marks,repeat=3):
        c=Counter(''.join(t))
        if any(c[j] not in (1,2) for j in '1234'): continue
        ordered+=1
        direction=''.join(j for j in '1234' if c[j]==2)
        if direction not in ('12','34'): continue
        v=tuple(int(u=='12')-int(u=='34') for u in t)
        raw=tuple(3*m-sum(v) for m in v)
        scale=max(map(abs,raw))//2
        assert scale in (1,2) and all(w%scale==0 for w in raw)
        x=tuple(w//scale for w in raw)
        k=tuple(map(abs,x)).index(2)
        sign=x[k]//2
        assert x==tuple(sign*w for w in positions(X,k))
        groups[direction,scale,sign]+=1
        # In both models the exceptional slot is indexed by its magnitude.
        # Joint tables move with that indexing. The signs remain hidden.
        for M,h in [(M4,H4),(M6,H6)]:
            indexed=tuple(tuple(M[(i-k)%3][(j-k)%3] for j in range(3))
                          for i in range(3))
            assert mean_score(indexed,h,x,(0,0,0))==F(1,2)
            assert mean_score(indexed,h,x,positions(B,k))==1
            assert mean_score(indexed,h,x,tuple(-w for w in positions(B,k)))==1
    assert ordered==90
    assert groups==Counter({('12',1,1):12,('12',2,-1):3,
                            ('34',1,-1):12,('34',2,1):3})
    print('All 90 admissible triples checked, including 30 in {12,34}.')
    print('Normalized groups',sorted(groups.items()))
    print('Both models: all 30 start at 1/2 and finish at 1 for either reference orientation.')


def matrices(r):
    """All integer 3 by 3 tables with row and column counts r."""
    for a in range(r+1):
        for b in range(r-a+1):
            for c in range(r-a+1):
                for d in range(max(0,r-a-b-c),min(r-b,r-c)+1):
                    yield ((a,b,r-a-b),(c,d,r-c-d),(r-a-c,r-b-d,a+b+c+d-r))


def check_identity():
    one=((1,1,1),)*3
    assert hist(one)==(4,2,0,2,1)
    assert hist(one,sign=-1)==(1,2,4,2,0)
    n=cases=flat=0
    for r in range(1,9):
        for M in matrices(r):
            n+=1
            assert all(sum(row)==r and min(row)>=0 for row in M+tuple(zip(*M)))
            unimpaired=True
            sums=[0]*5
            for i,j in product(range(3),repeat=2):
                x,b=positions(X,i),positions(B,j)
                p,q=hist(M,x,b),hist(M,x,b,-1)
                m=M[i][j]
                diff=tuple(a-c for a,c in zip(p,q))
                # h(0)=0. This coefficient test is valid for all other score values.
                assert diff==(r,0,-(r+m),0,m)
                assert (4*m==r+m)==(3*m==r)
                if j==0: sums=[0]*5
                sums=[a+b for a,b in zip(sums,diff)]
                if j==2: assert sums==[3*r,0,-4*r,0,r]
                unimpaired &= 3*m==r
                cases+=1
            assert unimpaired==(len(set(sum(M,())))==1)
            flat+=unimpaired
    print(f'All {n:,} equal-margin tables for r=1 through 8, covering {cases:,} placements.')
    print('All per-row pooled differences verified coefficient by coefficient.')
    print(f'Only {flat} tables pass all placements for a ratio of four, the uniform ones.')


def compare():
    for M,h in ((M4,H4),(M6,H6)):
        assert all(sum(v)==30 for v in M+tuple(zip(*M)))
        assert all(z>0 for row in M for z in row)
        slopes=[h[i+1]-h[i] for i in range(4)]
        assert 0<slopes[0]<slopes[1]<slopes[2]<slopes[3]
        assert mean_score(M,h,b=(0,0,0))==F(1,2)
        for s in (-1,1):
            assert mean_score(M,h,sign=s)==1
        assert 1+F(30,M[0][0])==h[4]
        print('Ratio',h[4], 'plus',hist(M),'minus',hist(M,sign=-1))
        moved=tuple(mean_score(M,h,b=positions(B,1),sign=s) for s in (1,-1))
        assert moved==((1,1) if M==M4 else (F(5,4),F(11,12)))
        print('Independent reference move at unchanged pairing counts:',*map(str,moved))
    assert mean_score(M4,H6)!=mean_score(M4,H6,sign=-1)
    assert mean_score(M6,H4)!=mean_score(M6,H4,sign=-1)


def extensions():
    # Use unit a=1, and n small magnitudes 1/n. Index by 1/n here.
    for n in range(2,26):
        x=[n]+[-1]*n
        c=Counter(abs(i+abs(j)) for i in x for j in x)
        c.subtract(abs(-i+abs(j)) for i in x for j in x)
        assert {v:k for v,k in c.items() if k}=={0:n*n-1,2:-n*n,2*n:1}
    print('One large and n small marks: identity verified for n=2 through 25.')
    # Equal mean fourth powers after independent addition of any centered triple.
    for i,j in product(range(-12,13),repeat=2):
        y=(i,j,-i-j)
        assert sum((x+b)**4-(b-x)**4 for x in X for b in y)==0
    print('All 625 centered reference triples tested preserve the fourth-power means.')
    # Log calibration countercheck without floating point.
    for b0 in range(1,1001):
        assert isqrt(2*b0*b0)**2!=2*b0*b0
    for n,p in product(range(2,130),range(1,81)):
        k=(n**p).bit_length()-1
        assert 2**k<=n**p<2**(k+1)
    print('Integer checks: 1,000 half-doubling comparisons and 10,240 power bounds.')
    assert [2**(k*k) for k in range(5)]==[1,2,16,512,65536]
    print('Five magnitudes from exact counts 1, 2, 16, 512 and 65536.')
    print('All exact checks passed.')


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled.')
    check_triples()
    check_identity()
    compare()
    extensions()
