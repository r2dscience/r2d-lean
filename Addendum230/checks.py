"""Independent finite checks for Addendum 230. Requires Python 3.10 or later."""
import csv
from pathlib import Path
from collections import Counter
from itertools import product
from math import comb, gcd

if not __debug__:
    raise RuntimeError("Enable assertions")

summary = []


def record(name, count, scope):
    summary.append((name, count, scope))
    print("PASS.", count, name)


def answers(M):
    nr,nc=len(M),len(M[0])
    seen=set()
    for start in range(nr):
        if start in seen: continue
        rows={start}
        while True:
            cols={j for i in rows for j,a in enumerate(M[i]) if a}
            new={i for i,r in enumerate(M) if any(r[j] for j in cols)}
            if rows==new:break
            rows=new
        seen.update(rows)
        yield len(rows),len(cols)
    assert len(seen)==nr


def margins(M,u,v):
    assert all(sum(r)==u for r in M) and all(sum(c)==v for c in zip(*M))
    h,l=len(M),len(M[0])
    assert h*u==l*v
    cc=list(answers(M))
    assert len(cc)<=gcd(h,l)
    assert all(a*u==b*v for a,b in cc)
    return cc


def factors():
    pairs=['13','12','24','14','34','23']
    U=[[int(i in P) for i in '1234'] for P in pairs]
    V=[[s.count(i) for i in '1234'] for s in ['11','12','22','44','34','33']]
    for X in (U,V):
        margins(X,2,3)
        for P,r in zip(pairs,X):
            assert all(not c or i in P for i,c in zip('1234',r))
    def tensor(X,Y):
        return [[a*b for a in r for b in t] for r in X for t in Y]
    for X,Y in product((U,V),repeat=2):
        M=tensor(X,Y)
        z=margins(M,4,9)
        assert len(z)==(1+(X==V))*(1+(Y==V))
        print('Common component sizes for the two-reference comparison',z)
    linked=[[a*b for i,a in enumerate(r) for b in (V if i<2 else U)[j]] for r in V for j in range(6)]
    assert sorted(margins(linked,4,9))==[(9,4),(9,4),(18,8)]
    print('Common component sizes for linked references',margins(linked,4,9))
    # Enumerate every one-reference set of whole row weights using the same positions.
    choices=[[(x,y) for x,y in ((2,0),(1,1),(0,2))] for P in pairs]
    count=Counter()
    for vals in product(*choices):
        M=[[w[P.index(i)] if i in P else 0 for i in '1234'] for w,P in zip(vals,pairs)]
        if [sum(c) for c in zip(*M)]!=[3]*4:continue
        count[len(margins(M,2,3))]+=1
    print('One-reference matrices by number of common answers',count)
    assert count=={1:9,2:6}
    for N in range(2,31):
        for n in range(1,N):
            h=comb(N,n)**2
            l=comb(N,n-1)*comb(N,n+1)
            assert h*n*(N-n)==l*(n+1)*(N-n+1)
    record('Independent product tables', 4, 'ordered pairs of U and V')
    record('Linked reference table', 1, 'the specified conditional second reference')
    record('One-reference row allocations', 3**len(pairs), 'three choices in each of six rows')
    record('One-reference tables with prescribed margins', sum(count.values()), 'row sum 2 and column sum 3')
    record('Switch count identities', sum(range(1, 30)), 'N from 2 through 30 and every interior split')
    return count


def profiles():
    def partitions(n,start=1):
        if n==0:yield ();return
        for j in range(start,n+1):
            for tail in partitions(n-j,j):yield (j,)+tail
    k=0
    for h in range(1,15):
        for profile in partitions(h):
            for u in range(1,7):
                legal=[v for v in range(1,h*u+1) if all((u*a)%v==0 for a in profile)]
                assert max(legal)==u*gcd(*profile)
                assert max(legal)*len(profile)<=h*u
                for v in range(1,h*u+1):
                    assert (v in legal)==(gcd(*profile)%(v//gcd(u,v))==0)
                k+=1
    print('Profile and initial group size comparisons',k)
    record('Profiles and initial group sizes', k, 'partitions of 1 through 14 and group sizes 1 through 6')


if __name__ == '__main__':
    factors()
    profiles()

    path = Path(__file__).resolve().parent / 'verification' / 'checks.csv'
    path.parent.mkdir(exist_ok=True)
    with path.open('w', encoding='utf8', newline='') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(['test', 'cases', 'range'])
        writer.writerows(summary)
