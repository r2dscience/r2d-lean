"""Finite checks for Reversible recurrence and the four-way comparison.
Run with Python 3.10 or newer. Standard library only. No floating-point tests.
The general proofs appear in the research note.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd
import sys

if not __debug__:
    sys.exit('Run with assertions enabled, without -O.')


def subsets(m, r):
    for inds in combinations(range(m), r):
        yield sum(1 << i for i in inds)


def entries(t):
    return [i for i in range(t.bit_length()) if t >> i & 1]


def all_subsets(a):
    b = a
    while True:
        yield b
        if not b:
            break
        b = (b-1) & a


def moments(hist):
    """Intersection totals, with the empty intersection counting all cycles."""
    c = Counter()
    for a, w in hist.items():
        for b in all_subsets(a):
            c[b] += w
    return c


def through(c, r):
    return {a:w for a,w in c.items() if a.bit_count() <= r and w}


def invert(hist,k):
    c = moments(hist)
    u = (1 << (2*k))-1
    for a in subsets(2*k,k):
        # Complement identity from inclusion-exclusion.
        rhs = sum((-1)**b.bit_count()*c[b] for b in all_subsets(a))
        assert rhs == hist[u^a]
        for sign in (1,-1):
            r = k if sign==(-1)**k else k-1
            low = sum((-1)**b.bit_count()*c[b] for b in all_subsets(a) if b!=a)
            got = sign*low + (2*c[a] if r==k else 0)
            assert got == hist[a] + sign*hist[u^a]


def parity_examples(k):
    """The parity witnesses giving the sharp lower bounds, and balance tests."""
    u = (1 << (2*k))-1
    for sign in (1,-1):
        r = k if sign==(-1)**k else k-1
        if r==0:
            continue
        fixed = sum(1 << i for i in range(2*r, k+r))
        histories=[Counter(),Counter()]
        for b in product((0,1),repeat=r):
            a = fixed | sum(1 << (2*i+t) for i,t in enumerate(b))
            assert a.bit_count()==k
            histories[sum(b)%2][a] += 1
        p,q = histories
        assert through(moments(p),r-1)==through(moments(q),r-1)
        a=next(iter(p))
        assert p[a]+sign*p[u^a] != q[a]+sign*q[u^a]
        if sign==-1:
            rev=Counter({u^b:w for b,w in p.items()})
            h0,h1=p+rev,q+rev
            assert through(moments(h0),r-1)==through(moments(h1),r-1)
            assert all(h0[b]==h0[u^b] for b in h0)
            assert any(h1[b]!=h1[u^b] for b in h1)
    if k==3:
        def show(h):
            return ' '.join(sorted(''.join(str(i+1) for i in entries(a))
                                   for a in h.elements()))
        print('Six-switch matched tables:')
        print('  balanced',show(h0))
        print('  biased  ',show(h1))


def rank(rows):
    """Exact row rank over the rationals by integer elimination."""
    pivots={}
    for row in rows:
        a=list(row)
        for j in range(len(a)):
            if not a[j]:
                continue
            if j not in pivots:
                pivots[j]=a
                break
            b=pivots[j]
            a=[b[j]*x-a[j]*y for x,y in zip(a,b)]
            g=gcd(*a)
            if g>1:
                a=[x//g for x in a]
    return len(pivots)


def rank_check(k):
    m=2*k
    u=(1<<m)-1
    allowed=list(subsets(m,k))
    rows=[]
    found={}
    tested=0
    for r in range(k+1):
        rows.extend([[int((a & b)==b) for a in allowed] for b in subsets(m,r)])
        base=rank(rows)
        for sign in (-1,1):
            new=[[int(x==a)+sign*int(x==(u^a)) for x in allowed]
                 for a in allowed if a<(u^a)]
            ok=rank(rows+new)==base
            need=k if sign==(-1)**k else k-1
            assert ok==(r>=need)
            if ok:
                found.setdefault(sign,r)
            tested+=1
    print(f'{m:2d} positions, {len(allowed):3d} patterns: net order {found[-1]}, pair-total order {found[1]}')
    return tested


def switch_checks(k):
    m=2*k
    u=(1<<m)-1
    allowed=list(subsets(m,k))
    assert len(allowed)==comb(m,k)
    for a in allowed:
        t=[a>>i&1 for i in range(m)]
        assert sum(t)==k
        assert all(((u^a)>>i&1)*k==sum(t)-k*t[i] for i in range(m))
        assert sum(1-x for x in t)==sum(t)
    # Prove the primitive coordinate constructions on this size.
    for i in range(m):
        b=next(s for s in allowed if s>>i&1)
        counts=Counter({b:1})
        for j in entries(b):
            if j!=i:
                w=next(s for s in subsets(m,k-1) if s & ((1<<i)|(1<<j))==0)
                counts[w|(1<<i)]+=1
                counts[w|(1<<j)]-=1
        x=[sum(w for s,w in counts.items() if s>>j&1) for j in range(m)]
        assert x==[k*int(i==j) for j in range(m)]
        xr=[sum(w for s,w in counts.items() if (u^s)>>j&1) for j in range(m)]
        assert xr==[1-k*int(i==j) for j in range(m)]
    h=Counter({a:(a*13+5)%11 for a in allowed})
    invert(h,k)
    parity_examples(k)


def small_lists():
    allowed=list(subsets(4,2))
    seen={}
    n=0
    for length in range(13):
        for hist in combinations_with_replacement(allowed,length):
            x=tuple(sum(a>>i&1 for a in hist) for i in range(4))
            d=tuple(hist.count(a)-hist.count(15^a) for a in (3,5,9))
            assert d==tuple(x[0]+x[i]-length for i in (1,2,3))
            assert seen.setdefault(x,d)==d
            assert (len(set(x))==1)==(d==(0,0,0))
            n+=1
    assert n==comb(18,6)
    print(f'Checked all {n:,} four-position histograms with at most 12 cycles.')


if __name__=='__main__':
    small_lists()
    for k in range(1,9):
        switch_checks(k)
    print('Complement, integer lattice, inversion and sharpness checks passed through 16 positions.')
    tests=sum(rank_check(k) for k in range(1,5))
    print(f'All {tests} rank tests passed.')

