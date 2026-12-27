"""Independent finite checks for R²D Addendum 217. Python 3.10+, standard library.
Count possible tables once with each labelling, with no unused row or column.
No observations, performance data or model responses are supplied by this program.
"""
from collections import Counter
from itertools import product, combinations, permutations
from math import factorial
import csv, io

def interval(h, a, c):
    return h + a - c, (h-c+1)*(a-c+1)+c-1

def table_check():
    out = io.StringIO()
    w = csv.writer(out, lineterminator='\n')
    w.writerow(('h','a','c','j','number_of_labelled_tables'))
    total = 0
    for h,a in product(range(1,5),repeat=2):
        cells = list(product(range(h),range(a)))
        hist = Counter()
        for mask in range(1,1 << (h*a)):
            table = {e for i,e in enumerate(cells) if mask & (1<<i)}
            if len({r for r,s in table}) < h or len({s for r,s in table}) < a:
                continue
            total += 1
            # Flood-fill the marks directly. No extremal formula is used here.
            left = set(table)
            c = 0
            while left:
                c += 1
                pending = [left.pop()]
                while pending:
                    i,k = pending.pop()
                    more = {(r,s) for r,s in left if i==r or k==s}
                    pending.extend(more)
                    left -= more
            j = len(table)
            hist[c,j] += 1
            assert (j > h and j > a) == (c < h and c < a)
        predicted = set()
        for c in range(1,min(h,a)+1):
            lo,hi = interval(h,a,c)
            predicted |= {(c,j) for j in range(lo,hi+1)}
        assert set(hist) == predicted
        for (c,j),v in sorted(hist.items()):
            w.writerow((h,a,c,j,v))
    assert total == 46312
    print("Labelled binary tables through 4 by 4, no unused labels:", total)
    print("Each interval complete. Every strict-gain test passed.")
    assert [interval(100,100,c) for c in (100,75,50,25,1)] == [
        (100,100),(125,750),(150,2650),(175,5800),(199,10000)]
    return out.getvalue()

def dial_check():
    for n in range(2,8):
        readings = range(n)
        wirings = list(permutations(readings))
        assert len(wirings)==factorial(n)
        assert {tuple(sorted(pi)) for pi in wirings} == {tuple(readings)}
        assert {((0+d)%n) for d in readings} == set(readings)
        # All fixed subsets of queried positions, with every possible reply.
        for k in range(n+1):
            for qs in combinations(readings,k):
                counts = Counter(tuple(pi[q] for q in qs) for pi in wirings)
                assert set(counts.values()) == {factorial(n-k)}
    print("All wirings, every sampled subset on 2–7 positions: (n-k)! completions.")
    print("Unordered full sweeps coincide for every wiring.")

def shear_check():
    Z = range(-3,4)
    count = 0
    for x,y,u,v in product(Z,repeat=4):
        assert x*u+y*v == (x+y)*u + y*(v-u)
        count += 1
    print("Exact integer shear comparisons:",count)

def check():
    data = table_check()
    dial_check()
    shear_check()
    return data

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled.')
    check()
