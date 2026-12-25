"""Independent finite checks. Python 3 standard library, no data downloads."""
from collections import Counter
from itertools import product, permutations
if not __debug__:
    raise RuntimeError("Run without -O so that checks remain enabled.")
cases = matchings = 0
for n in range(7):
    for a,b in product(range(n+1),repeat=2):
        overlap, changes = Counter(), Counter()
        for perm in permutations(range(n)):
            j = sum(i<a and p<b for i,p in enumerate(perm))
            d = sum((i<a) != (p<b) for i,p in enumerate(perm))
            overlap[j] += 1
            changes[d] += 1
            assert d+2*j == a+b
            matchings += 1
        cases += 1
        assert sorted(overlap) == list(range(max(0,a+b-n),min(a,b)+1))
        assert sorted(changes) == list(range(abs(a-b),min(a+b,2*n-a-b)+1,2))
        assert (min(overlap)>0)==(a+b>n)
        if (n,a,b)==(4,2,2):
            assert overlap == {0:4,1:16,2:4} and changes == {0:4,2:16,4:4}
        if (n,a,b)==(4,3,2):
            assert overlap == {1:12,2:12}
print(f"Checked {cases} margins and {matchings} indexed matchings through N=6.")
B=(0,1)
tables=list(product(B,repeat=2))
for p in tables:
    for a in product(B,repeat=4):
        assert (a[p[0]]!=a[p[1]]) == (p[0]!=p[1] and a[0]!=a[1])
for h in B:
    assert sum(x[0]!=x[1] and y[0]==y[1] and x[h]==y[h] for x,y in product(tables,repeat=2))==2
for u in B:
    for rule in B:
        counts=Counter()
        for x,y,v in product(B,repeat=3):
            p=(v if rule else x^y)^u
            counts[x,y,p]+=1
            assert ((x^y^u)==(v^u)) == (v==(x^y))
        assert sum(k for (x,y,p),k in counts.items() if p==x^y^u)==(4 if rule else 8)
        for i in range(3):
            pairs=Counter()
            for t,k in counts.items():
                pairs[t[:i]+t[i+1:]]+=k
            assert sorted(pairs.values())==[2]*4
print("Checked all binary routes, two single-trial counts and parity projections.")
# Exhaust the graph criterion on two histories and two probes.
cells=list(product(B,repeat=2))
blocks=list(product(B,repeat=4))
count=0
for avail,c,y,m in product(blocks,blocks,blocks,tables):
    conflict=any(avail[q] and avail[2+q] and c[q]==c[2+q] and y[q]!=y[2+q] for q in B)
    lookup={}
    works=True
    for i,(h,q) in enumerate(cells):
        if avail[i]:
            key=q,c[i],m[h]
            if lookup.setdefault(key,y[i])!=y[i]: works=False
    assert works == (not conflict or m[0]!=m[1])
    count+=1
print(f"Checked {count} boundary factorizations with partial domains.")
