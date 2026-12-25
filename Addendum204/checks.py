"""Finite checks on recombination. Python 3.10+, standard library.
Group examples test the algebra before adding the continuous shell conditions.
"""
from itertools import combinations, product, permutations
from fractions import Fraction as F
from math import gcd


def retractions(n):
    for r in range(n):
        for fixed in combinations(range(1,n),r):
            image=(0,)+fixed
            free=[i for i in range(n) if i not in image]
            for values in product(image,repeat=len(free)):
                f=list(range(n))
                for i,v in zip(free,values):
                    f[i]=v
                yield tuple(f)


def group_tables():
    for n in range(2,7):
        yield 'C'+str(n), [[(i+j)%n for j in range(n)] for i in range(n)]
    yield 'C2 x C2', [[i^j for j in range(4)] for i in range(4)]
    perms=list(permutations(range(3)))
    yield 'S3', [[perms.index(tuple(p[j] for j in q)) for q in perms]
                 for p in perms]


def group_test(name,t):
    n=len(t)
    g=range(n)
    inv=[next(j for j in g if t[i][j]==t[j][i]==0) for i in g]
    assert all(t[t[a][b]][c]==t[a][t[b][c]] for a,b,c in product(g,repeat=3))
    maps=list(retractions(n))
    def cancellation(e):
        return all(e[t[i][inv[j]]]==e[t[inv[j]][i]]==0
                   for i,j in product(g,repeat=2) if e[i]==e[j])
    passes={e:cancellation(e) for e in maps}
    cases=accepted=nontrivial=0
    for e,f in product(maps,repeat=2):
        if any(e[f[i]] or f[e[i]] or (i and e[i]==f[i]==0) for i in g):
            continue
        cases+=1
        direct=(len(set(zip(e,f)))==n==len(set(e))*len(set(f))
                and all(t[e[i]][f[i]]==t[f[i]][e[i]]==i for i in g)
                and all(h[t[i][j]]==t[h[i]][h[j]]
                        for h in (e,f) for i,j in product(g,repeat=2)))
        assert (passes[e] and passes[f])==direct
        accepted+=direct
        nontrivial+=direct and len(set(e))>1 and len(set(f))>1
    print(f'{name:8} {len(maps):5} {cases:7} {accepted:8} {nontrivial:8}')
    return cases,accepted



def profile_test(name,t):
    # No constituent maps are supplied here. Test all two-count tables
    # valued in {0,1,2}, with joint value (0,0) at the identity alone.
    n=len(t)
    G=range(n)
    counts=accepted=nontrivial=0
    vals=list(product(range(3),repeat=2))[1:]
    def profiles(m):
        return [(m[g], tuple(h for h in G if m[t[g][h]]==0),
                tuple(h for h in G if m[t[h][g]]==0)) for g in G]
    def subgroup(H):
        return all(t[a][b] in H for a in H for b in H)
    for row in product(vals,repeat=n-1):
        pairs=((0,0),)+row
        u,v=zip(*pairs)
        A=[i for i in G if v[i]==0]
        B=[i for i in G if u[i]==0]
        f=profiles(u)
        h=profiles(v)
        pres=(set(f)=={f[i] for i in A} and set(h)=={h[i] for i in B})
        direct=(len(A)*len(B)==n and subgroup(A) and subgroup(B)
                and {t[a][b] for a in A for b in B}==set(G)
                and all(t[a][b]==t[b][a] and pairs[t[a][b]]==(u[a],v[b])
                        for a in A for b in B))
        assert pres==direct
        counts+=1
        accepted+=pres
        nontrivial+=pres and len(A)>1 and len(B)>1
    print(f'{name:8} {counts:8} {accepted:7} {nontrivial:8}')
    return counts,accepted,nontrivial

def wt(a):
    return sum(t*t for t in a)


def split(a,b):
    return tuple(F(x+y,2) for x,y in zip(a,b)),tuple(F(x-y,2) for x,y in zip(a,b))


def signs():
    outcomes=set()
    for u,v in product((-1,1),repeat=2):
        a,b=(2*u,0),(v,v)
        assert (wt(a),wt(b))==(4,2)
        c,d=split(a,b)
        outcomes.add((2*wt(c),2*wt(d)))
    assert outcomes=={(5,1),(1,5)}
    print('Four sign choices give exactly two second splits.')


def mark_test():
    cases=0
    for i,j,k,l in product(range(-5,6),repeat=4):
        a,b=(i,j),(k,l)
        if not wt(a)+wt(b):
            continue
        c,d=split(a,b)
        assert all(t+s==v and t-s==w for t,s,v,w in zip(c,d,a,b))
        assert wt(a)+wt(b)==2*(wt(c)+wt(d))
        x,y,z=2*(i*k+j*l),2*(i*l-j*k),wt(a)-wt(b)
        assert x*x+y*y+z*z==(wt(a)+wt(b))**2
        assert 2*(wt(c)-wt(d))==x
        if wt(a):
            p,_=split(a,(0,0))
            assert 2*wt(p)==F(wt(a),2) and wt(p)==F(wt(a),4)
            assert (p,p)!=(p,(0,0))
        cases+=1
    print(cases,'nonzero signed examples checked with exact rationals.')


def granularity():
    count=0
    for q in range(2,14):
        for p in range(1,q):
            if gcd(p,q)!=1:
                continue
            for h in range(1,9):
                assert (F(p,q)**h).denominator==q**h
                count+=1
    print(count,'integer-resolution denominator checks passed.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable assertions.')
    print('Group     maps   pairs   direct  nontriv')
    totals=list(zip(*(group_test(*data) for data in group_tables())))
    print('Totals:', *(sum(row) for row in totals))
    print('Group      tables  direct  nontriv')
    sums=list(zip(*(profile_test(*data) for data in group_tables())))
    print('Totals:', *(sum(row) for row in sums))
    signs()
    mark_test()
    granularity()
