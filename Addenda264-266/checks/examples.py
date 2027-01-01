"""Enumerate finite examples for Addenda 264–266 with integer and rational arithmetic."""
from itertools import product, combinations
from math import prod, comb
from fractions import Fraction
from collections import Counter

def outcomes():
    single=range(1)
    all_six=range(6)
    accepted=[set(single),set(all_six)]
    pairs=list(product(accepted,repeat=2))
    assert [len(a&b) for a,b in pairs]==[1,1,1,6]
    assert [len(a)*len(b) for a,b in pairs]==[1,6,6,36]
    cat=list(map(set,combinations(range(4),2)))
    allowed=lambda a,b,c: not (a&b&c) and len(a|b|c)==4
    assert sum(allowed(a,b,c) for a,b,c in product(cat,repeat=3))==90
    assert all(sum(allowed(a,a,c) for c in cat)==1 for a in cat)
    assert all(sum(allowed(a,set(range(4))-a,c) for c in cat)==6 for a in cat)
    print('264.1 and 264.4. Both direction tables and all 216 triples passed.')
    tab=[]
    for i,j in product([0,1],repeat=2):
        x=i,0,j
        tab.append(sum(8*prod(1+(v==w) for v,w in zip(x,x[1:]))*
                       prod(1+h*v for v in x) for h in range(2)))
    assert tab==[64,48,48,40] and Fraction(tab[0]*tab[3],tab[1]*tab[2])==Fraction(10,9)
    print('264.2 and 264.3. Three-site counts',tab,'and cross ratio 10/9.')
    groups=[3,3,6,7] # A=1, B=2, C=4
    W=lambda U: 6**sum((H&U)==H for H in groups)
    assert [W(U) for U in [0,1,2,4,3,5,6,7]]==[1,1,1,1,36,1,6,1296]
    def exponent(i,j,U):
        a,b=W(U|i|j)*W(U),W(U|i)*W(U|j)
        k=0
        while a>b:
            assert a%6==0
            a//=6
            k+=1
        assert a==b
        return k
    for i,j in combinations([1,2,4],2):
        k=7-i-j
        assert exponent(i,j,0)==groups.count(i+j)
        assert exponent(i,j,k)-exponent(i,j,0)==1
    print('264.5. All eight group counts and three reconstructions passed.')
def cubic():
    V=list(product(range(4),repeat=3))
    counts=Counter()
    for i,j in combinations(V,2):
        e=int(sum(min(abs(x-y),4-abs(x-y)) for x,y in zip(i,j))==1)
        counts[6-e]+=1
    assert counts=={5:192,6:1824}
    print('266.1. Periodic lattice of side four. Pair counts by half-boundary',dict(counts))
    for s in [0,1]:
        for ends in product([0,1],repeat=6):
            r=sum(ends)-6*s
            val=prod(k*k-r*r for k in range(1,7))
            assert (r%7==0)==all(b==s for b in ends)
            assert val==(518400 if r==0 else 0)
    print('266.2. All 128 local filters agreed.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    outcomes()
    cubic()
