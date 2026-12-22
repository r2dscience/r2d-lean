"""Exact finite checks for the R²D note on directional balance and replacement.
Python 3.10 or later, no external dependencies. Run without -O.
Each mark is a bit mask. A position belongs to the mark if its bit is one.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, factorial

if not __debug__:
    raise SystemExit("Enable assertions by running without -O.")


def marks(k):
    return tuple(sum(1 << i for i in a) for a in combinations(range(2*k),k))


def invert(t, k):
    return ((1 << (2*k))-1) ^ t


def incidence(t, k):
    return tuple((t >> j) & 1 for j in range(2*k))


def differences(k):
    # The positive representatives contain the first switch.
    types = [a for a in marks(k) if a&1]
    return {a: tuple(int(a==b)-int(a==invert(b,k)) for b in types)
            for a in marks(k)}


def total(h, rows):
    return tuple(map(sum, zip(*(rows[a] for a in h))))


def marked_triples(k):
    words = marks(k)
    d = differences(k)
    u = (1 << (2*k))-1
    counts = Counter()
    exact = Counter()
    all_vectors = defaultdict(set)
    slots = defaultdict(Counter)
    for a,b,c in product(words,repeat=3):
        # Every position must be on at least once and off at least once.
        if (a&b&c) or (a|b|c)!=u:
            continue
        mark = (a&b)|(b&c)|(a&c)
        assert mark in d
        assert tuple(sum((t >> i) & 1 for t in (a,b,c)) for i in range(2*k)) == (
            tuple(1+v for v in incidence(mark,k)))
        v=total((a,b,c),d)
        counts[mark]+=1
        all_vectors[mark].add(v)
        for j,t in enumerate((a,b,c)):
            slots[mark,j][t]+=1
        cancel_pair = any((i^j)==u for i,j in ((a,b),(b,c),(a,c)))
        assert (v==d[mark])==cancel_pair
        exact[mark]+=int(cancel_pair)
    expected = sum((factorial(k)//(factorial(i)*factorial(j)*factorial(k-i-j)))**2
                   for i in range(k+1) for j in range(k+1-i))
    assert len(counts)==len(words) and set(counts.values())=={expected}
    assert set(exact.values())=={3*comb(2*k,k)-3}
    for v in words:
        assert len(all_vectors[v])==1+(expected-exact[v])//6
        assert all(set(slots[v,j])==set(words) for j in range(3))
        # A higher test using two copies of v's complement accepts only v.
        t = invert(v,k)
        assert [a for a in words if (a|t)==u and not a&t]==[v]
        if k==2:
            for j in range(3):
                assert sorted(slots[v,j].values())==[1,2,2,2,2,6]
                assert slots[v,j][v]==6 and slots[v,j][t]==1
    print(f'{2*k} switches: {expected} ordered triples per output, '
          f'{exact[words[0]]} agree with the output net, '
          f'{len(all_vectors[words[0]])} distinct net vectors.')


def classify(k, max_r):
    """Complete dynamic enumeration over equivalent partial histories.
    Use exact positional integer codes, with no carry in the relevant range.
    Store the common net if unique and None once two different nets are found.
    Appending the same mark to different nets cannot remove a difference.
    """
    base=2*max_r+1
    def code(v):
        return sum(t*base**i for i,t in enumerate(v))
    d=differences(k)
    patterns=[(code(incidence(a,k)),code(d[a])) for a in marks(k)]
    rows={0:0}
    case_count=0
    for r in range(1,max_r+1):
        nxt={}
        for x,z in rows.items():
            for a,b in patterns:
                q=x+a
                if q in nxt and nxt[q] is None:
                    continue
                new=None if z is None else z+b
                if q not in nxt:
                    nxt[q]=new
                elif nxt[q]!=new:
                    nxt[q]=None
        rows=nxt
        if r<2:
            continue
        n=0
        for x,z in rows.items():
            if all(0<x//base**i%base<r for i in range(2*k)):
                n+=1
                assert (z is not None)==(r==2 or k<=2), (k,r,x)
        # Count these totals independently as a coefficient of
        # (t+...+t^(r-1))^(2k) by inclusion/exclusion.
        t=k*(r-2)
        expected=sum((-1)**j*comb(2*k,j)*comb(t-j*(r-1)+2*k-1,2*k-1)
                     for j in range(t//(r-1)+1))
        assert n==expected
        if r>=3:
            case_count+=n
    print(f'{2*k} switches: all {case_count:,} interior profiles for r=3..{max_r} verified.')
    return case_count


def multiplicities():
    k=2
    d=differences(k)
    w={0:Counter({(0,0,0):1})}
    for r in range(1,10):
        nxt=Counter()
        for z,n in w[r-1].items():
            for v in d.values():
                nxt[tuple(a+b for a,b in zip(z,v))]+=n
        assert sum(nxt.values())==6**r
        w[r]=nxt
    e=(1,0,0)
    assert w[3][e]==15
    assert w[6][0,0,0]==1860
    # A fixed six-mark comparison, with three different cuts.
    for r,types in [(1,6),(2,19),(3,44)]:
        allowed=set(w[r]) & set(w[6-r])
        assert len(allowed)==types
        assert sum(w[r][z]*w[6-r][tuple(-v for v in z)] for z in allowed)==1860
    # Nine marks, either a single comparison or three specified groups.
    nine=sum(w[3][a]*w[3][b]*w[3][c] for a,b,c in product(d.values(),repeat=3)
             if tuple(sum(t) for t in zip(a,b,c))==e)
    assert nine==15**4==50625 and w[9][e]==195426
    print('Six-mark completions 1860; fixed nine-mark hierarchy 50625; flat 195426.')


def six_example():
    def mask(t):
        return sum(1<<(int(c)-1) for c in t)
    s=[tuple(map(mask,h.split())) for h in ['123 145 456','124 135 456']]
    rows={a:incidence(a,3) for a in marks(3)}
    assert total(s[0],rows)==total(s[1],rows)==(2,1,1,2,2,1)
    d=differences(3)
    assert total(s[0],d)==d[mask('145')] and total(s[1],d)!=d[mask('145')]


if __name__=='__main__':
    for k in range(1,5):
        marked_triples(k)
    n=sum(classify(k,r) for k,r in [(1,12),(2,12),(3,7),(4,5)])
    print(f'{n:,} profile tests at length at least three.')
    multiplicities()
    six_example()
    print('All checks passed.')

