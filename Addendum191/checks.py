"""Independent local finite checks; not a substitute for Lean."""
from collections import Counter
from itertools import product
for n in range(1, 9):
    worlds=[tuple(x) for x in product((0,1), repeat=n)]
    even=[w for w in worlds if sum(w)%2==0]
    odd=[w for w in worlds if sum(w)%2==1]
    assert len(even)==len(odd)==2**(n-1)
    assert not set(even)&set(odd)
    tested=0
    for mask in product((0,1),repeat=n):
        k=sum(mask)
        if k==n: continue
        idx=[i for i,b in enumerate(mask) if b]
        project=lambda w: tuple(w[i] for i in idx)
        a,b=Counter(map(project,even)),Counter(map(project,odd))
        assert a==b
        assert len(a)==2**k
        assert all(v==2**(n-k-1) for v in a.values())
        tested+=len(a)
    assert tested==3**n-2**n
    for prefix in product((0,1),repeat=n-1):
        a,b=sum(prefix)%2,1-sum(prefix)%2
        assert a!=b
        assert sum(prefix+(a,))%2==0
        assert sum(prefix+(b,))%2==1
    # Verify propagation of either initial membership along every
    # cube edge. A connected edge graph admits precisely these two solutions.
    propagated=[]
    for initial in (0,1):
        f={(0,)*n:initial}
        queue=[(0,)*n]
        for w in queue:
            for i in range(n):
                v=w[:i]+(1-w[i],)+w[i+1:]
                expected=1-f[w]
                if v in f:
                    assert f[v]==expected
                else:
                    f[v]=expected
                    queue.append(v)
        assert len(f)==2**n
        propagated.append({w for w,m in f.items() if m})
    assert {frozenset(x) for x in propagated}=={frozenset(even),frozenset(odd)}
    print(f"n={n}: {len(even)} realizations per phase; {tested} proper patterns; {2**(n-1)} opposite completions; both edge classifications checked")
print("All independent finite checks passed.")
