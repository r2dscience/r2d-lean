"""Independent finite checks for Addendum 231. Requires Python 3.10 or later."""
import csv
from pathlib import Path
from collections import Counter
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions")

summary = []


def record(name, count, scope):
    summary.append((name, count, scope))
    print("PASS.", count, name)


def cases():
    w=list(product((0,1),repeat=3))
    def check(proj):
        ys={}
        for s,i,j in w:ys.setdefault(proj(s,i,j),[]).append(s^i)
        assert len(set(map(len,ys.values())))==1
        return len(ys),len(next(iter(ys.values()))),all(len(set(a))==1 for a in ys.values())
    assert check(lambda s,i,j:(i,j))==(4,2,False)
    assert check(lambda s,i,j:s^i)==(2,4,True)
    assert check(lambda s,i,j:(s^i,j))==(4,2,True)

    # A reciprocal renewal permutes the 8 cases. A fresh two-way reference
    # for the restricted comparison is supplied at every renewal.
    assert set((s^i,j,i) for s,i,j in w)==set(w)
    for t in range(10):
        cases=list(product((0,1), (0,1), (0,1),range(2**t)))
        u=2**(t+1)
        assert Counter((s,i) for s,i,j,k in cases)==Counter(dict.fromkeys(product((0,1),repeat=2),u))
        assert Counter(s^i for s,i,j,k in cases)==Counter({0:2*u,1:2*u})
        after={(s^i,a,j,2*k+i) for s,i,j,k in cases for a in (0,1)}
        assert after==set(product((0,1),(0,1),(0,1),range(2**(t+1))))
    record('Reciprocal permutation', len(w), 'all three-bit inputs')
    record('Repeated enclosure', 10, 'stages 0 through 9')
    print('Repeated enclosure and the reciprocal alternative verified')


def subsets(rule,h,l):
    # Test |S| l <= |neighbors| h for every subset of incoming labels.
    for mask in range(1,1<<h):
        nb=0
        for i in range(h):
            if mask&(1<<i):nb|=rule[i]
        if mask.bit_count()*l>nb.bit_count()*h:return False
    return True


def construct(rule,h,l):
    # Independent feasibility test. Enumerate row allocations by recursion.
    g=gcd(h,l);u=l//g;v=h//g
    def search(i,left):
        if i==h:return not any(left)
        def row(j,qty):
            if j==l:
                return qty==0 and search(i+1,left)
            top=min(qty,left[j]) if rule[i]&(1<<j) else 0
            for value in range(top,-1,-1):
                left[j]-=value
                ok=row(j+1,qty-value)
                left[j]+=value
                if ok:return True
            return False
        return row(0,u)
    return search(0,[v]*l)


def rules():
    alln=good=0
    for h,l in product(range(1,5),repeat=2):
        for rule in product(range(1<<l),repeat=h):
            ok=subsets(rule,h,l)
            assert construct(rule,h,l)==ok
            alln+=1;good+=ok
    print('Admissibility tables up to 4 by 4',alln, 'with uniform realization',good)
    record('Admissibility tables', alln, 'all binary tables with each side from 1 through 4')
    record('Uniformly realizable tables', good, 'subset condition and separate whole-count search agree')


if __name__ == '__main__':
    cases()
    rules()

    path = Path(__file__).resolve().parent / 'verification' / 'checks.csv'
    path.parent.mkdir(exist_ok=True)
    with path.open('w', encoding='utf8', newline='') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(['test', 'cases', 'range'])
        writer.writerows(summary)
