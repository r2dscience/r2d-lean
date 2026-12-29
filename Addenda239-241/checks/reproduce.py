"""Reproduce the finite examples. Python 3.10+, standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

def projected(m,j):
    """Count the whole threshold region by monotonicity in each coordinate."""
    assert 0 <= j <= m
    a,b=[1],[1]
    for i in range(1,j+1):
        u,v=a[-1]*(m+1-i),b[-1]*(m+i)
        g=gcd(u,v)
        a.append(u//g)
        b.append(v//g)
    y=j
    n=0
    for x in range(j+1):
        lhs,rhs=a[x]*b[j],a[j]*b[x]
        while lhs*a[y] < rhs*b[y]:
            y-=1
            assert y>=0
        n+=(1 if x==0 else 2)*(2*y+1)
    return n

def brute(m,j):
    c=[comb(2*m,i) for i in range(2*m+1)]
    threshold=c[m]*c[m+j]
    return sum(u*v>=threshold for u in c for v in c)

def six_decimals(num,den):
    # Exact round to nearest, ties to even. No log evaluation is needed.
    q,r=divmod(num*10**6,den)
    q+=int(2*r>den or (2*r==den and q%2==1))
    return f'{q//10**6}.{q%10**6:06d}'

def check239():
    tests=0
    for m in range(1,32):
        for j in range(m+1):
            assert projected(m,j)==brute(m,j)
            tests+=1
    counts=[projected(4,j) for j in (1,2,3)]
    assert counts==[5,13,29]
    print('239. All',tests,'small threshold counts agree with full enumeration. Resolution 4 gives',counts)
    chapter=next((ROOT/'text').glob('addendum-239-*.md')).read_text(encoding='utf-8')
    for j in (16,32,64,128,256,512,1024):
        m=j*j
        n=projected(m,j)
        k=projected(m,j+1)-n
        assert k>=4
        row=f'| {m:,} | {j:,} | {n:,} | {k:,} | {six_decimals((m+1)**k,m**k)} |'
        assert row in chapter, row
        print(row)

def check240():
    for p in range(1,5):
        for n in range(9):
            words=list(product(range(p),repeat=n))
            profiles={tuple(w.count(j) for j in range(p)) for w in words}
            assert len(words)==p**n
            assert len(profiles)==comb(n+p-1,p-1)<=(n+1)**(p-1)
    for n in range(24):
        d=Counter(x+b for x in range(n+1) for b in (0,1))
        assert len(d)==n+2 and d[0]==d[n+1]==1
        assert all(d[i]==2 for i in range(1,n+1))
        assert sum(d.values())==2*(n+1)
    for size in (6,4,3):
        reading=lambda x:x//size
        assert Counter(map(reading,range(24)))=={i:size for i in range(24//size)}
        assert all(reading(x)//(12//size)==x//12 for x in range(24))
    assert 5//4==6//4 and 5//6!=6//6
    assert all((x//3)//2==x//6 for x in range(24))
    w=Fraction(2)
    for _ in range(30):
        t=w*Fraction(3,2)
        z=t*Fraction(4,3)
        assert z==2*w and t.denominator==z.denominator==1
        w=z
    print('240. Word and totals counts, 24 update maps, three partitions and 30 two-step renewals agree.')

def check241():
    direct=[u//2 for u in range(8)]
    left=[u//4 for u in range(8)]
    right=[[2*x+v//4 for v in range(8)] for x in range(2)]
    staged=[right[x][v] for x in left for v in range(8)]
    assert Counter(direct)=={i:2 for i in range(4)}
    assert Counter(left)=={0:4,1:4}
    assert Counter(right[0]+right[1])=={i:4 for i in range(4)}
    assert Counter(staged)=={i:16 for i in range(4)}
    assert direct[5]==right[left[4]][1]==2
    records={}
    improved={}
    for n,ys in [(1,direct),(2,staged)]:
        for y in ys:
            q=(1,4,4,y)
            records.setdefault(q,set()).add(Fraction(n,4))
            improved.setdefault((q,n==2),set()).add(Fraction(n,4))
    assert len(records)==4 and all(r=={Fraction(1,4),Fraction(1,2)} for r in records.values())
    assert len(improved)==8 and all(len(r)==1 for r in improved.values())
    for a,b,n,m,p in product(range(1,6),range(1,6),range(1,6),range(1,6),range(1,7)):
        same_mean=(p**n*a)**m*b**n==(p**m*a)**n*b**m
        assert same_mean==(a==b or n==m)
    for d in range(-8,9):
        if d:
            assert abs(2*d-d)==abs(d)
            for n,m in product(range(12),repeat=2):
                assert abs(d*n-d*m)==abs(d)*abs(n-m)
    print('241. All 4 terminal readings admit both rates. One intermediate mark resolves all 8 records.')
    print('241. 3,750 whole-count comparisons and 2,304 signed resolution comparisons agree.')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use Python with assertions enabled.')
    check239()
    check240()
    check241()
