"""Independent finite checks for Addendum 229. Requires Python 3.10 or later."""
import csv
from pathlib import Path
from fractions import Fraction as F
from math import prod, comb
from itertools import product
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")

summary = []


def record(name, count, scope):
    summary.append((name, count, scope))
    print("PASS.", count, name)


def r(N,i):
    return F((i+1)*(N+1-i),i*(N-i))
def ordp(n,p):
    a=0
    while n%p==0:
        n//=p
        a+=1
    return a
def exponent(q,p):
    return ordp(q.numerator,p)-ordp(q.denominator,p)
def det(M):
    if not M:return 1
    return sum((-1)**i*a*det([row[:i]+row[i+1:] for row in M[1:]]) for i,a in enumerate(M[0]))
for N,ps,expected in [(2,[2],2),(3,[3],1),(4,[2,3],4),(5,[2,5],-1),(6,[2,3,5],6),(7,[3,5,7],1)]:
    row=[r(N,i) for i in range(1,N//2+1)]
    assert all(r(N,i)==r(N,N-i) for i in range(1,N))
    E=[[exponent(q,p) for q in row] for p in ps]
    assert det(E)==expected
    print("N, factors, determinant",N,*row,expected)
a,b,c,d=[r(8,i) for i in range(1,5)]
assert a*b==c*c*d==4
assert det([[exponent(q,p) for q in (a,b,c)] for p in (2,5,7)])!=0
def route(x,word):
    yield x
    for t in word:
        i=t
        y=x*r(8,t)
        assert y.denominator==1
        assert x*(i+1)*(9-i)==y*i*(8-i)
        x=y.numerator
        yield x
A=(2,1)
B=(3,4,3)
assert list(route(20,A))==[20,35,80]
assert list(route(20,B))==[20,32,50,80]
for m in range(13):
    counts=Counter()
    for path in product((A,B),repeat=m):
        x=20
        for w in path:x=list(route(x,w))[-1]
        assert x==20*4**m
        n=sum(map(len,path))
        assert n==2*m+path.count(B)
        counts[n]+=1
    assert counts==Counter({2*m+j:comb(m,j) for j in range(m+1)})
print("Mixtures verified",2**13-1)
for m in range(1,101):
    for j in range(m+1):
        for h in range(m+1):
            assert ((2*m+h)+(2*m+(m-j))==5*m)==(h==j)
    for i in range(2*m+1):
        assert (i%(m+1)==m)==(i==m)
for m in range(1,10):
    for word in product((0,1),repeat=2*m):
        reg=0
        for a in word:reg=(reg+a)%(m+1)
        assert (reg==m)==(sum(word)==m)
print("Whole words for the completion test", sum(4**m for m in range(1,10)))
for k in range(1,14):
    for n in range(2**(k+1)+1):
        bits=[n//2**j%2 for j in range(k)]
        assert sum(x*2**j for j,x in enumerate(bits))==n%2**k
        assert (n//2)%(2**(k-1))==(n%2**k)//2
        assert (1-bits[0])==(n+1)%2
print("All finite checks passed.")


if __name__ == '__main__':
    record('Small switch determinant tests', 6, 'N from 2 through 7')
    record('Alternative routes', 2, 'both eight-switch routes from 20 to 80')
    record('Route mixtures', sum(2**m for m in range(13)), 'all ordered mixtures from 0 to 12 blocks')
    record('Complement tests', sum((m+1)**2 for m in range(1,101)), 'm from 1 through 100 and both counts from 0 through m')
    record('Completion words', sum(4**m for m in range(1,10)), 'binary words of length 2m for m from 1 through 9')
    record('Binary registers', sum(2**(k+1)+1 for k in range(1,14)), 'widths from 1 through 13 and counts from 0 through 2^(k+1)')

    path = Path(__file__).resolve().parent / 'verification' / 'checks.csv'
    path.parent.mkdir(exist_ok=True)
    with path.open('w', encoding='utf8', newline='') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(['test', 'cases', 'range'])
        writer.writerows(summary)
