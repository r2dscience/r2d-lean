"""Independent finite regression checks for Addendum 203 (Python 3 standard library)."""
from itertools import product
from math import gcd, lcm, isqrt

def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n)+1))

def partitions(n):
    def go(xs, m):
        if len(xs) == n:
            yield tuple(xs)
        else:
            for v in range(m+2):
                yield from go(xs+[v], max(m,v))
    yield from go([0],0)

def stable(xs, perm):
    n = len(xs)
    return all((xs[i]==xs[j]) == (xs[perm[i]]==xs[perm[j]])
               for i in range(n) for j in range(i+1,n))

total_partitions = 0
for n in range(2,9):
    parts = list(partitions(n))
    total_partitions += len(parts)
    cyclic = {xs for xs in parts if stable(xs, [(i+1)%n for i in range(n)])}
    expected = {tuple(i%d for i in range(n)) for d in range(1,n+1) if n%d==0}
    assert cyclic == expected
    perms = [list(range(i))+[i+1,i]+list(range(i+2,n)) for i in range(n-1)]
    symmetric = {xs for xs in parts if all(stable(xs, p) for p in perms)}
    assert symmetric == {tuple(range(n)), (0,)*n}
    print(f"N={n} partitions={len(parts)} shift-stable={len(cyclic)} all-permutation-stable={len(symmetric)}")
print(f"Partitions tested: {total_partitions}")

intervals=0
covers=0
for N in range(1,301):
    ds=[d for d in range(1,N+1) if N%d==0]
    for d,e in product(ds, repeat=2):
        if d<e and e%d==0:
            intervals+=1
            cover=not any(d<f<e and f%d==0 and e%f==0 for f in ds)
            assert cover == prime(e//d)
            covers+=cover
print(f"Refinement intervals: {intervals}; prime covers: {covers}")

triples=0
for a,b,c in product(range(1,19), repeat=3):
    L=lcm(a,b,c)
    ab=lcm(a,b)
    pairs={(u%a,u%b) for u in range(ab)}
    g=gcd(a,b)
    assert pairs=={(x,y) for x in range(a) for y in range(b) if (x-y)%g==0}
    assert len(pairs)==ab and ab*g==a*b
    assert (len(pairs)==a*b)==(g==1)
    fibers={xy:set() for xy in pairs}
    for u in range(L):
        fibers[(u%a,u%b)].add(u%c)
    assert all(len(z)==L//ab for z in fibers.values())
    triples+=1
print(f"Joint pair/triple count and continuation checks: {triples}")

R=1
nonzero=0
types=set()
for n in range(2,2001):
    pp=[]
    for p in range(2,n+1):
        if n%p or not prime(p):
            continue
        v=n
        while v%p==0:
            v//=p
        if v==1:
            pp.append(p)
    assert len(pp)<=1
    new=lcm(R,n)
    assert new//R == (pp[0] if pp else 1)
    if pp:
        nonzero+=1
        types.add(pp[0])
    R=new
print(f"Arithmetic extensions: 1999; nonzero increments: {nonzero}; prime types: {len(types)}")
print("All finite checks passed.")
