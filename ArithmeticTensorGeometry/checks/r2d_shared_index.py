"""Exact finite checks for Counting before the shared index.
Run with Python 3.10+ without -O. Uses only the standard library.
The pair of peers is one local context at one site.
"""
from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Enable assertions by running without -O.")

positions = frozenset(range(1,5))
marks = tuple(frozenset(s) for s in combinations(positions,2))
contexts = tuple(product(marks,repeat=2))


def allowed(*t):
    return all(0 < sum(i in a for a in t) < len(t) for i in positions)


def label(h):
    return frozenset(i for i in positions if sum(i in a for a in h)==2)


def witness(b):
    return (positions-b,positions-b)


def responses(b):
    return {u for u in contexts if allowed(b,*u)}


def determinant(rows):
    # Fraction-free elimination with row pivoting.
    a=[list(row) for row in rows]
    n=len(a)
    prev=sign=1
    for i in range(n-1):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None:
            return 0
        if j!=i:
            a[i],a[j]=a[j],a[i]
            sign=-sign
        pivot=a[i][i]
        for r in range(i+1,n):
            for c in range(i+1,n):
                numerator=pivot*a[r][c]-a[r][i]*a[i][c]
                assert numerator%prev==0
                a[r][c]=numerator//prev
            a[r][i]=0
        prev=pivot
    return sign*a[-1][-1]


def check():
    histories = [h for h in product(marks,repeat=3) if allowed(*h)]
    assert Counter(map(label,histories))=={b:15 for b in marks}
    accepted = {u:frozenset(b for b in marks if allowed(b,*u)) for u in contexts}
    assert Counter(map(len,accepted.values()))=={1:6,2:24,6:6}
    for b in marks:
        assert accepted[witness(b)]=={b}
        assert len(responses(b))==15
        for c in marks:
            assert len(responses(b)&responses(c))=={0:6,1:8,2:15}[len(b&c)]
            assert len(responses(b)^responses(c))=={0:18,1:14,2:0}[len(b&c)]
    # The unweighted table on histories and one ordered pair factors locally.
    table = [[int(allowed(label(h),*u)) for u in contexts] for h in histories]
    assert sum(map(sum,table))==1350
    assert len(set(map(tuple,table)))==6
    for h,row in zip(histories,table):
        for u,entry in zip(contexts,row):
            assert entry==sum(int(label(h)==b)*int(b in accepted[u]) for b in marks)
    print("90 histories by 36 contexts, 1,350 permissions, six response classes.")
    # In the symmetric tensor, count each common class once.
    # Direct intersection is independent of the tensor expansion below.
    for m in (2,3):
        weight=0
        for us in product(contexts,repeat=m):
            actual = len(frozenset.intersection(*(accepted[u] for u in us)))
            expanded = sum(all(allowed(b,*u) for u in us) for b in marks)
            assert actual==expanded
            weight+=actual
        assert weight==6*15**m
        for bs in product(marks,repeat=m):
            restricted=len(frozenset.intersection(*(accepted[witness(b)] for b in bs)))
            assert restricted==int(len(set(bs))==1)
        print(f"{m} sites, all {36**m:,} entries checked, total {weight:,}, diagonal size 6.")
    types=sorted(set(accepted.values()),key=len)
    assert len(types)==19
    yesno=[[int(bool(a&b)) for b in types] for a in types]
    assert determinant(yesno)==7
    assert all(yesno[-1]) and all(r[-1] for r in yesno)
    print("19 distinct contexts after merging duplicates. Existence determinant 7.")
    zeta=[[int(c<=a) for c in types] for a in types]
    assert determinant(zeta)==1
    for m in (2,3):
        for js in product(range(19),repeat=m):
            yes=int(bool(frozenset.intersection(*(types[j] for j in js))))
            signed=sum({1:1,2:-1,6:7}[len(c)]*all(zeta[j][i] for j in js)
                       for i,c in enumerate(types))
            assert yes==signed
        print(f"{m} sites, signed 19-term expansion verified.")
    # Overlapping shared indices: one binary label on ABC and one ternary
    # label on BC. Each site chooses its own witness coordinates.
    binary=marks[:2]
    ternary=marks[:3]
    def diagonal(*bs):
        return len(frozenset.intersection(*(accepted[witness(b)] for b in bs)))
    for a,b,c,j,k in product(binary,binary,binary,ternary,ternary):
        assert diagonal(a,b,c)*diagonal(j,k)==int(a==b==c and j==k)
    # Two copies supply all words of length two; select seven.
    words=tuple(product(marks,repeat=2))[:7]
    for a,b,c in product(words,repeat=3):
        assert diagonal(a[0],b[0],c[0])*diagonal(a[1],b[1],c[1])==int(a==b==c)
    print("Overlapping indices and a seven-value three-site restriction passed.")


if __name__=="__main__":
    check()

