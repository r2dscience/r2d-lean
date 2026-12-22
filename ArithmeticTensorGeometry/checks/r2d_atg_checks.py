"""Finite checks for R²D and arithmetic tensor geometry. Python 3.10+, no packages.
Run with python3 r2d_atg_checks.py. Do not disable assertions.
All enumerations are local. The analytic proofs are given separately in the note.
"""
from collections import Counter, defaultdict
from itertools import product, combinations, permutations
from fractions import Fraction
from math import log2, comb, sqrt, isclose, factorial
import sys

if not __debug__:
    sys.exit("Please run without -O so the verification assertions are active.")


def rank(m):
    """Exact rank over the rationals, dropping repeated rows first."""
    a = [list(map(Fraction, r)) for r in dict.fromkeys(map(tuple, m))]
    pos = 0
    for j in range(len(a[0])):
        k = next((i for i in range(pos, len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[k], a[pos] = a[pos], a[k]
        for i in range(pos + 1, len(a)):
            if a[i][j]:
                s = a[i][j]/a[pos][j]
                a[i] = [x-s*y for x,y in zip(a[i], a[pos])]
        pos += 1
        if pos == len(a):
            break
    return pos


def cut(rows, mask):
    """Return common labels, matrix and a left-neighborhood count."""
    split = [(tuple(x for i,x in enumerate(r) if (mask>>i)&1),
              tuple(x for i,x in enumerate(r) if not ((mask>>i)&1))) for r in rows]
    left, right = (sorted(set(c)) for c in zip(*split))
    parent = {}
    def find(a):
        parent.setdefault(a, a)
        while a != parent[a]:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    edges = set(split)
    for a,b in edges:
        parent[find((0,a))] = find((1,b))
    mat = [tuple(int((a,b) in edges) for b in right) for a in left]
    return [find((0,a)) for a,b in split], mat, len(set(mat))


def switches():
    even, odd = ([t for t in product((0,1), repeat=8) if sum(t)%2 == p] for p in (0,1))
    assert len(even)==len(odd)==128 and not set(even)&set(odd)
    plus = even + [(0,)*7+(1,)]
    outcomes = Counter()
    # Masks with the last bit absent represent all 127 unordered proper cuts.
    for m in range(1,128):
        for R in (even,odd):
            ids,M,_=cut(R,m)
            assert set(Counter(ids).values())=={64} and len(set(ids))==rank(M)==2
        ids,M,rows=cut(plus,m)
        assert len(set(ids))==1
        r = rank(M)
        assert r==(2 if m.bit_count() in (1,7) else 3)
        if m==127:
            assert rows==3
        outcomes[r]+=1
    assert outcomes==Counter({2:8,3:119})
    print("All 127 cuts agree for even and odd. After record 129: common classes 1, rank counts",dict(outcomes))
    counts=0
    for labels in product(range(3),repeat=8):
        # Each partition has one representation in order of first appearance.
        if set(labels)!={0,1,2} or not labels.index(0)<labels.index(1)<labels.index(2):
            continue
        blocks=[[i for i in range(8) if labels[i]==j] for j in range(3)]
        for p,R in enumerate((even,odd)):
            out=Counter(tuple(sum(t[i] for i in b)%2 for b in blocks) for t in R)
            assert out=={x:32 for x in product((0,1),repeat=3) if sum(x)%2==p}
            for i,j in combinations(range(3),2):
                assert sum(n for t,n in out.items() if t[i]!=t[j])==64
        counts+=1
    assert counts==966
    print("Unordered three-block partitions:",counts,"| both rules: four fibers of 32, d^2 = 1/2, calibrated cost = 3/2")
    assert rank([[1,1],[1,0]])==rank([[1,0],[0,1]])==2
    assert rank([[1,1,0],[0,1,1]]*2)==rank([[1,1,0],[0,1,1],[1,2,1]])==2
    assert rank([[1,1,0],[0,1,1],[1,1,1]])==3


def entropy(p):
    return -sum(x*log2(x) for x in (p,1-p) if x)


def divergence(p,q):
    return sum(x*log2(x/y) for x,y in ((p,q),(1-p,1-q)) if x)


def tagged():
    # Two branches at A,B,C. All three sites see the branch.
    R=[((0,i),(0,i),(0,0)) for i in range(2)]+[((1,0),(1,i),(1,i)) for i in range(2)]
    L, M, _=cut(R,1)
    Rids, N, _=cut(R,4)
    assert len(set(L))==len(set(Rids))==rank(M)==rank(N)==3
    for n in range(1,8):
        left,right,alltypes=(defaultdict(set) for _ in range(3))
        for row in product(range(4),repeat=n):
            k=sum(i<2 for i in row)
            a,b=tuple(L[i] for i in row),tuple(Rids[i] for i in row)
            left[k].add(a)
            right[k].add(b)
            hist=tuple(row.count(i) for i in range(4))
            alltypes[hist].add((a,b))
        for k in range(n+1):
            assert (len(left[k]),len(right[k]))==(comb(n,k)*2**k,comb(n,k)*2**(n-k))
        for hist,pairs in alltypes.items():
            for labels,words in ((L,{x for x,y in pairs}),(Rids,{y for x,y in pairs})):
                expected=factorial(n)
                for z in set(labels):
                    expected//=factorial(sum(h for v,h in zip(labels,hist) if v==z))
                assert len(words)==expected
    print("Tagged copies: all complete words up to n=7 agree with both counting formulas.")
    for n in (1,2,4,8,16,32,128,512,2048):
        z=1+2*log2(comb(n,n//2))/n
        assert 3-2*log2(n+1)/n-1e-11 <= z <=3
        print(f"n={n:4}: largest branch-histogram value per copy {z:.8f}")
    p=2/3
    assert isclose(3-(1+2*entropy(p)),2*divergence(p,.5))
    print(f"Exact 3. Native weighted {1+2*entropy(p):.10f}. Critical squared-error exponent {divergence(.5,p):.10f}.")
    # Explicit finite integer checks. Branch A now has one extra private binary label.
    for n in (3,9,60,240,768):
        sizes=[comb(n,k)*4**k*2**(n-k) for k in range(n+1)]
        assert sum(sizes)==6**n
        for gamma in (0.01,0.05,0.1):
            keep=[k for k in range(n+1) if divergence(k/n,p)<=gamma+2*log2(n+1)/n]
            drop=sum(size for k,size in enumerate(sizes) if k not in keep)
            assert drop==0 or log2(drop)-n*log2(6) <= -n*gamma+1e-10
            rate=1+2*log2(sum(comb(n,k) for k in keep))/n
            assert rate<=3+1e-10


def group_example():
    # Product convention: ab applies b first. Coordinates indexed by 0,1,2.
    G=list(permutations(range(3)))
    def mul(a,b):
        return tuple(a[b[i]] for i in range(3))
    e=G[0]
    def reps(g):
        s=(-1)**sum(g[i]>g[j] for i,j in combinations(range(3),2))
        # columns are images of e1-e3 and e2-e3 in that basis
        M=tuple(int(g[j]==i)-int(g[2]==i) for i,j in product(range(2),repeat=2))
        return 1,s,*M
    assert rank([reps(g) for g in G])==6
    def mm(P,Q):
        a,b,c,d=P
        x,y,z,w=Q
        return a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w
    for a,b in product(G,repeat=2):
        assert reps(mul(a,b))[2:]==mm(reps(a)[2:],reps(b)[2:])
    for g in G:
        u,s,a,b,c,d=reps(g)
        assert u+s+2*(a+d)==6*int(g==e)
    def ok(a,b,c,d):
        return mul(mul(a,b),mul(c,d))==e
    R,S=([x for x in product(G,repeat=4) if ok(*(x[i] for i in order))]
        for order in [(0,1,2,3),(0,2,1,3)])
    assert len(R)==len(S)==216 and len(set(R)&set(S))==108
    for k in range(1,15):
        def proj(R):
            return Counter(tuple(g for i,g in enumerate(row) if (k>>i)&1) for row in R)
        assert proj(R)==proj(S)
    for rel,expected in ((R,[6,18,6]),(S,[18,6,6])):
        assert [rank(cut(rel,m)[1]) for m in (3,5,9)]==expected
    print("S3: 216 records each, 108 shared. Pair cuts: (6,18,6) versus (18,6,6).")
    for L in (2+2*sqrt(2),4):
        print(f"Square spectral value {2*log2(2+2**(L/2)):.10f}")


def completion_totals():
    """Keep aggregate responses, including the empty list. Compare to Theorem 3."""
    def totals(rows,n):
        unique=set(map(tuple, rows))
        r=rank(list(unique))
        a=max(map(max,unique))
        out={(0,)*len(rows[0])}
        for k in range(1,n+1):
            out |= {tuple(x+y for x,y in zip(t,v)) for t in out for v in unique}
            assert comb(k+r,r)<=len(out)<=(1+a*k)**r
        return len(out)
    R=[x for x in product((0,1),repeat=8) if not sum(x)%2]
    for table,r in [(R,2),(R+[(0,)*7+(1,)],3)]:
        _,M,_=cut(table,15)
        assert totals(M,8)==comb(8+r,r)
    assert totals([(1,0),(0,1),(1,1)],8)==81
    for entries in product(range(3),repeat=6):
        M=[entries[i:i+2] for i in range(0,6,2)]
        totals(M,5)
    print("Aggregate completions: 45 then 165. Rank bounds checked on all 729 ternary 3-by-2 tables.")
    for a,b,c,d in product(range(4), repeat=4):
        assert (a*c+b*d)-(a*d+b*c)==(a-b)*(c-d)
    for E in product(range(-2,3),repeat=4):
        sums=[sum(s*t for s,t in zip(E,word))**2 for word in product((-1,1),repeat=4)]
        assert sum(sums)==16*sum(t*t for t in E)
    print("Paired differences and the signed second moment passed.")



if __name__=="__main__":
    switches()
    completion_totals()
    tagged()
    group_example()
    print("All finite checks passed.")
