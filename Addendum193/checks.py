"""Independent finite enumerations, not part of the Lean kernel."""
from itertools import product, combinations
from collections import Counter
E = list(product(range(2), repeat=2))
def landscape(s):
    labels = [0,0,0,1] if s == 0 else [0,1,1,1]
    c = Counter(labels)
    return c[0],c[1]
def total(p):return sum(p)
def bias(p):return p[0]-p[1]
native=Counter(landscape(e[0]) for e in E)
assert native == {(3,1):2,(1,3):2}
assert Counter(total(landscape(e[0])) for e in E)=={4:4}
assert Counter(bias(landscape(e[0])) for e in E)=={2:2,-2:2}
assert all(v==1 for v in Counter((bias(landscape(s)),t) for s,t in E).values())
for s in range(2):
    before=(2,2); challenged=landscape(s)
    retained=(before,challenged,challenged,challenged)
    transient=(before,challenged,before,before)
    def persists(p):return p[0]!=p[1] and p[2]==p[1] and p[3]==p[2]
    assert persists(retained) and not persists(transient)
    assert total(before)==total(challenged) and bias(before)!=bias(challenged)
print("Four enclosing cases, two retained landscapes, one total read; 2 signed fibers and 4 joint singletons.")
print("Two retained episodes and two transient episodes checked.")
def selectors(read, req):
    classes=sorted(set(read(e) for e in E))
    return [a for a in product(range(2),repeat=len(classes))
            if all(a[classes.index(read(e))]==req(e) for e in E)]
assert len(selectors(lambda e:landscape(e[0]),lambda e:e[0]))==1
assert len(selectors(lambda e:4,lambda e:e[0]))==0
assert len(selectors(lambda e:bias(landscape(e[0])),lambda e:e[0]))==1
assert len(selectors(lambda e:landscape(e[0]),lambda e:e[1]))==0
print("All selectors for the four-case model checked.")
n=0
for mask in product(range(2),repeat=4):
    xs=[k for k in range(4) if mask[k]]
    for ret in product(range(2),repeat=4):
        for read in product(range(2),repeat=2):
            for extra in product(range(2),repeat=4):
                for l in range(2):
                    nl=sum(ret[e]==l for e in xs)
                    nr=sum(read[ret[e]]==read[l] for e in xs)
                    merged=any(read[ret[e]]==read[l] and ret[e]!=l for e in xs)
                    assert nl<=nr and (nl<nr)==merged and (nl==nr)==(not merged)
                    assert sum(sum(read[ret[e]]==read[l] and extra[e]==b for e in xs) for b in range(2))==nr
                    n+=1
print(f"{n:,} fiber comparison / equality / strictness / split cases checked.")
m=0
for r in product(range(2),repeat=4):
    for target in product(range(2),repeat=4):
        factor=any(all(f[r[e]]==target[e] for e in range(4)) for f in product(range(2),repeat=2))
        constant=all(r[a]!=r[b] or target[a]==target[b] for a in range(4) for b in range(4))
        assert factor==constant
        m+=1
print(f"{m:,} reconstruction iff fiber-constancy cases checked.")
print("All independent finite checks passed.")
