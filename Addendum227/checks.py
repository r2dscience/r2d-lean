"""Independent finite checks for Addendum 227. Requires Python 3.10 or later."""
import csv
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import lcm
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")

summary = []


def record(name, count, scope):
    summary.append((name, count, scope))
    print("PASS.", count, name)


def once(b,x,y,sgn):
    for q in (x,y):
        if sgn>0:
            b,rem=divmod(b*q.numerator,q.denominator)
        else:
            b,rem=divmod(b*q.denominator,q.numerator)
        if rem: return False
    return True
ratios=sorted({F(p,q) for p in range(1,13) for q in range(1,p+1)})
results=Counter()
for x,y in product(ratios,repeat=2):
    m=x*y
    d=lcm(x.denominator,m.denominator)
    u=lcm(x.numerator,m.numerator)
    for b in range(1,109):
        ok1,ok2=once(b,x,y,+1),once(b,x,y,-1)
        assert (ok1,ok2)==(b%d==0,b%u==0)
        results[ok1,ok2]+=1
        if ok1: assert all(v%1==0 for v in (b*x,b*m))
        if ok2: assert all(v%1==0 for v in (b/x,b/m))
    assert once(lcm(d,u),x,y,1) and once(lcm(d,u),x,y,-1)
print(len(ratios),sum(results.values()),results)
for x in ratios:
 for n in range(1,9):
  assert lcm(*[(x**j).denominator for j in range(n+1)])==x.denominator**n
  assert lcm(*[(x**j).numerator for j in range(n+1)])==x.numerator**n
print('Repeated-ratio criterion verified.')


if __name__ == '__main__':
    record('Two-step divisibility comparisons', sum(results.values()),
           'ordered reduced ratios from 1 to 12 with numerator at most 12 and starting counts 1 through 108')
    record('Common starting counts', len(ratios)**2, 'one least common multiple per ratio pair')
    record('Repeated ratios', len(ratios)*8, 'one through eight repetitions of each reduced ratio')

    path = Path(__file__).resolve().parent / 'verification' / 'checks.csv'
    path.parent.mkdir(exist_ok=True)
    with path.open('w', encoding='utf8', newline='') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(['test', 'cases', 'range'])
        writer.writerows(summary)
