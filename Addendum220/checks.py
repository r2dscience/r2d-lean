"""Independent finite checks for the research note. Requires only Python 3."""
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
import csv

def partitions(n, seq=(0,)):
    """Every partition once, using order of first occurrence as label."""
    if len(seq) == n:
        yield seq
    else:
        for x in range(2+max(seq)):
            yield from partitions(n,seq+(x,))

def sizes(p):
    ct=Counter(p)
    return tuple(ct[x] for x in p)

def inspect(n):
    buckets=defaultdict(list)
    for p in partitions(n):
        buckets[sizes(p)].append(p)
    total=admitted=equal=0
    for t,group in buckets.items():
        if max(t)==1:
            continue
        for p,q in product(group,repeat=2):
            total+=1
            if len(set(zip(p,q))) < n:
                continue
            admitted+=1
            a,b,c,ab=0,0,0,0
            for i,j in permutations(range(n),2):
                if p[i]==p[j]:
                    if q[i]==q[j]: ab+=1
                    else: a+=1
                elif q[i]==q[j]: b+=1
                else: c+=1
            assert ab==0 and all(x*x<=n for x in t)
            assert 0<a==b<=c and a==sum(x-1 for x in t)
            assert c==sum(n+1-2*x for x in t)
            assert (a==c)==(n==4 and all(x==2 for x in t))
            equal+=int(a==b==c)
    return (n,sum(map(len,buckets.values())),total,admitted,equal)


def unrestricted(n):
    # Compare only matching same-answer totals, a necessary condition.
    buckets=defaultdict(list)
    for p in partitions(n):
        a=sum(x-1 for x in sizes(p))
        if a>0 and 3*a==n*(n-1):
            buckets[a].append(p)
    count=0
    for group in buckets.values():
        for p,q in product(group,repeat=2):
            if len(set(zip(p,q))) < n:
                continue
            count+=1
            assert n in (3,4)
            if n==3:
                assert sorted(sizes(p))==sorted(sizes(q))==[1,2,2]
            else:
                assert set(sizes(p))==set(sizes(q))=={2}
    return count

def check_cycle(n):
    N=2*n+1
    W=[Counter() for _ in range(n)]
    for x,y in permutations(range(N),2):
        d=min((x-y)%N,(y-x)%N)
        W[d-1][min(x,y),max(x,y)]+=1
    s=sum(W,Counter())
    assert len(s)==n*N and all(k==2 for k in s.values())
    dot=lambda v,w:sum(z*w[t] for t,z in v.items())
    t=dot(s,s)
    for i,v in enumerate(W):
        b=dot(v,s)
        q=dot(v,v)
        assert q==b==4*N and t==4*N*n
        assert Fraction(b*b,q*t)==Fraction(1,n)
        assert all(dot(v,w)==0 for w in W[:i])

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run with assertions enabled")
    out=Path(__file__).parent/'verification'
    out.mkdir(exist_ok=True)
    rows=[(*inspect(n),unrestricted(n)) for n in range(2,9)]
    assert sum(x[-2] for x in rows)==6 and [x[-1] for x in rows]==[0,6,6,0,0,0,0]
    with (out/'partitions.csv').open('w',newline='',encoding='utf-8') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['N','partitions','locally balanced ordered pairs with some t>1','joint cells distinct','equal contributions under local balance','equal contributions without imposing local balance'])
        w.writerows(rows)
    print('Ordered pairs of partitions on 2 through 8 alternatives checked by class-size groups.')
    print('Six balanced extremal pairs on four alternatives. Removing local balance adds six on three.')
    for n in range(1,41): check_cycle(n)
    print('Odd cycles with 1 through 40 classes verified using exact agreement counts.')
