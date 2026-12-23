"""Finite checks for Addendum 189, Entropy as Squared Length. Python 3.10+, standard library only.
The checks verify the discrete identities. No test of a particular continuous
adelic space and no use of the target cone equality as a numerical oracle.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, log, prod, isclose

def parts(n):
    if n==1:
        yield (0,)
    else:
        for x in parts(n-1):
            for j in range(max(x)+2):
                yield x+(j,)

def entropy(x):
    n=len(x)
    return sum((w/n)*log(n/w) for w in Counter(x).values())

def tables(x):
    return prod(w**w for w in Counter(x).values())

def close(a,b):
    assert isclose(a,b,rel_tol=2e-12,abs_tol=2e-12),(a,b)

def grouping():
    tally=nested=direct=0
    for n in range(1,8):
        for x in parts(n):
            tally+=1
            tx=tables(x)
            close(log(n)-log(tx)/n,entropy(x))
            if n<=5:
                actual=sum(all(x[i]==x[v] for i,v in enumerate(f)) for f in product(range(n),repeat=n))
                assert actual==tx
                direct+=1
            for f in parts(max(x)+1):
                y=tuple(f[i] for i in x)
                nested+=1
                wx,wy=Counter(x),Counter(y)
                val=sum(log(wy[j]/wx[i]) for i,j in zip(x,y))/n
                assert tables(y)>=tx
                close(val,entropy(x)-entropy(y))
                close(val,log(tables(y)/tx)/n)
    print('Partitions through 7 atoms:',tally,'nested pairs:',nested,'direct table enumerations:',direct)
    x=(0,1,2,2); y=(0,0,1,1)
    assert tables(x)==4 and tables(y)==16
    close((entropy(x)-entropy(y))/log(2),.5)

def counts182():
    pairs=list(combinations(range(4),2))
    sizes=Counter()
    for seq in product(pairs,repeat=3):
        a=Counter(i for pair in seq for i in pair)
        if all(1<=a[j]<=2 for j in range(4)):
            sizes[tuple(j for j in range(4) if a[j]==2)]+=1
    assert len(sizes)==6 and set(sizes.values())=={15}
    labels=tuple(s for s,k in sizes.items() for _ in range(k))
    rev=tuple(min(s,tuple(j for j in range(4) if j not in s)) for s in labels)
    assert len(set(rev))==3
    assert tables(labels)==15**90 and tables(rev)==30**90
    close(entropy(labels),log(6)); close(entropy(labels)-entropy(rev),log(2))
    print('Addendum 182:',len(pairs)**3,'triples;',len(labels),'admitted;',dict(sizes))

def probe():
    # First k levels of the counts-only embedding, explicitly enumerated
    x=(0,1,2,2);y=(0,0,1,1)
    n=len(x)
    for k in range(1,7):
        count=0
        for a in product(range(n),repeat=k+1):
            px=all(x[a[0]]!=x[i] for i in a[1:])
            py=all(y[a[0]]!=y[i] for i in a[1:])
            assert not py or px
            count+=px
        assert count==sum(w*(n-w)**k for w in Counter(x).values())
    for x in ((0,1,2,2),(0,0,1,1),(0,)*5,tuple(range(6))):
        n=len(x)
        val=sum((w/n)*sum((1-w/n)**k/k for k in range(1,401)) for w in Counter(x).values())
        close(val,entropy(x))
    print('Probe indicators: exhaustive levels 1–6, series checks at level 400 passed.')

def signs():
    # Determine the integer score g by the triangular equations, not by fitting a power.
    g={0:Q(0),1:Q(1)}
    for n in range(2,101):
        inside=sum(comb(n,k)*g[abs(n-2*k)] for k in range(1,n))
        g[n]=(n*2**n-inside)/2
        assert g[n]==n*n
    ab=list(product((0,1),repeat=2))
    a,b=zip(*ab);c=tuple(i^j for i,j in ab)
    for u,v in combinations((a,b,c),2):
        assert len(set(zip(u,v)))==4
    close(entropy([i+j for i,j in ab])/log(2),1.5)
    print('Unique integer scores computed to 100; all three binary pairings and the two-sign entropy checked.')

def digits():
    # All weakly decreasing profiles with 1 to 4 digits and weights 0 to 5.
    tests=0
    for n in range(1,5):
        profiles=[tuple(reversed(a)) for a in combinations_with_replacement(range(6),n)]
        for a,b in product(profiles,repeat=2):
            x=a+(0,);y=b+(0,)
            by_prefix=sum((x[k-1]-x[k])*(y[l-1]-y[l])*min(k,l)
                          for k,l in product(range(1,n+1),repeat=2))
            assert by_prefix==sum(i*j for i,j in zip(a,b))
            tests+=1
    print('Prefix pairings and digit sums:',tests,'integer profile pairs.')
    for p in (2,3,5):
        for d in range(1,10):
            cuts=[p**(j/d) for j in range(d+1)]
            close(sum(log(b/a) for a,b in zip(cuts,cuts[1:])),log(p))
    # Addendum 184 matching counts, followed by the unequal-class counterexample.
    a=[3,1]*128;b=[1,3]*128
    assert sum(i*i for i in a)==1280 and sum(i*j for i,j in zip(a,b))==768
    fine=(0,1,2,2)
    assert sum(w*w for w in Counter(fine).values())==6
    assert log(16/6)<entropy(fine)
    close(entropy(fine),1.5*log(2))
    reweighted=(0,1,2)
    close(entropy(reweighted)-entropy((0,0,1)),(2/3)*log(2))
    print('Scale interval splits, Addendum 184 and changed counting unit passed.')

def coupling():
    # On m*M equiprobable pairs (j,u), R=floor((M*j+u)/m) is uniform.
    tests=0
    for m,M in product(range(1,65),repeat=2):
        cv=Counter(); forward=[set() for _ in range(m)]; back=[set() for _ in range(M)]
        for j,u in product(range(m),range(M)):
            r=(M*j+u)//m
            cv[r]+=1;forward[j].add(r);back[r].add(j)
        assert len(cv)==M and set(cv.values())=={m}
        assert max(map(len,forward))*m<=M+2*m
        assert max(map(len,back))*M<=m+2*M
        tests+=1
    print('Finite rank coupling:',tests,'size pairs checked, both directions.')

if __name__=='__main__':
    if not __debug__: raise SystemExit('Run with assertions enabled.')
    for test in [grouping,counts182,probe,signs,coupling,digits]: test()
    print('All finite checks passed.')
