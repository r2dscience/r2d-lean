"""Independent finite checks for Addendum 228. Requires Python 3.10 or later."""
import csv
from pathlib import Path
from fractions import Fraction as F
from math import lcm, prod, isqrt
from itertools import product
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")

summary = []


def record(name, count, scope):
    summary.append((name, count, scope))
    print("PASS.", count, name)


def denom(xs):
    return lcm(*(x.denominator for x in xs))
def walk(xs):
    z=F(1)
    yield z
    for a in xs:
        z*=a
        yield z
def check_word(xs):
    pp=list(walk(xs)); d=denom(pp); k=pp[-1]
    def viable(v):
        for q in xs:
            v,r=divmod(v*q.numerator,q.denominator)
            if r:return False
        return True
    assert viable(d)
    assert not any(viable(v) for v in range(1,min(25,d)))
    if k.denominator==1:
        assert all(viable(d*k.numerator**j) for j in range(5))
    else:
        m=d.bit_length()
        assert (d*k**m).denominator>1
    return k,d
def graphs():
    result=Counter()
    opts=(None,F(1,3),F(1,2),F(2,3),F(1),F(3,2),F(2),F(3))
    for e in product(opts,repeat=4):
        if not any(e[:2]) or not any(e[2:]):continue
        cycles=[q for q in (e[0],e[3]) if q]
        if e[1] and e[2]:cycles.append(e[1]*e[2])
        int_ok=all(z.denominator==1 for z in cycles)
        real_ok=all(z>=1 for z in cycles)
        # There is only one nonempty simple path per starting type at most.
        D=[(t or F(1)).denominator for t in (e[1],e[2])]
        d=[max(F(1),1/(t or F(1))) for t in (e[1],e[2])]
        vals=[(i//2,i%2,q) for i,q in enumerate(e) if q]
        assert int_ok==all((q*D[x]/D[y]).denominator==1 for x,y,q in vals)
        assert real_ok==all(q*d[x]>=d[y] for x,y,q in vals)
        # Direct recursion for the requirements at depth 1, 2 and 3.
        paths=[{F(1)},{F(1)}]
        for _ in range(3):
            prev=paths
            paths=[{F(1)}|{q*p for i,j,q in vals if i==x for p in prev[j]} for x in range(2)]
        assert int_ok==([denom(row) for row in paths]==D)
        assert real_ok==([1/min(row) for row in paths]==d)
        result[int_ok,real_ok]+=1
    return result
def splits(N):
    return [F((i+1)*(N-i+1),i*(N-i)) for i in range(1,N)]
def schedules():
    rows=[]
    for N in range(2,13):
        ratios=splits(N)
        assert prod(ratios)==N*N
        assert all(v==F(N*(j+1),N-j) for j,v in enumerate(walk(ratios)))
        counts=Counter()
        for signs in product((1,-1),repeat=N-1):
            word=[r**s for r,s in zip(ratios,signs)]
            k,d=check_word(word)
            z=F(N,1)/prod((r for r,s in zip(ratios,signs) if s==-1),start=F(1))
            assert z*z==k
            if k.denominator==1:
                assert isqrt(k.numerator)**2==k and z.denominator==1
                counts[k.numerator]+=1
        rows.append((N,2**(N-1),sum(counts.values()),dict(sorted(counts.items()))))
    return rows
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    tests=graphs()
    print('Two-type systems (whole, floor) and frequencies',sum(tests.values()),tests)
    rows=schedules()
    print('N, patterns, indefinitely repeatable patterns, frequency by multiplier')
    for row in rows:print(*row)
    assert rows[2][2:]==(1,{16:1})
    assert rows[3][2:]==(7,{1:4,4:2,25:1})
    print('Patterns checked',sum(x[1] for x in rows))
    print('All checks passed.')
    record('Two-type systems', sum(tests.values()), 'seven positive ratios or absence per directed edge and no empty row')
    record('Signed switch schedules', sum(row[1] for row in rows), 'all signs for N from 2 through 12')
    record('Indefinitely repeatable schedules', sum(row[2] for row in rows), 'positive whole multiplier among those signs')

    path = Path(__file__).resolve().parent / 'verification' / 'checks.csv'
    path.parent.mkdir(exist_ok=True)
    with path.open('w', encoding='utf8', newline='') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(['test', 'cases', 'range'])
        writer.writerows(summary)
