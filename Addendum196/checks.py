"""Finite arithmetic / algorithm diagnostics for R2D continuation routing.
Not an encryption implementation. All randomness is deterministic test sampling.
Python 3 standard library only.
"""
from collections import deque
from itertools import product
from math import comb
from fractions import Fraction
from random import Random
from time import perf_counter

def route(w, v, E):
    """Integer class max-flow, no subordinate realizations. Also builds intervals."""
    assert sum(w)==sum(v)
    n,m=len(w),len(v)
    end=n+m+1
    C={}
    def add(a,b,c):
        C[a,b]=c
        C[b,a]=0
    for i,a in enumerate(w): add(0,i+1,a)
    for j,b in enumerate(v): add(n+1+j,end,b)
    for i,j in sorted(E): add(i+1,n+1+j,sum(w))
    R=C.copy()
    adj=[[] for _ in range(end+1)]
    for a,b in C: adj[a].append(b)
    M=0
    while True:
        prev={0:None}
        q=deque([0])
        while q and end not in prev:
            a=q.popleft()
            for b in adj[a]:
                if b not in prev and R[a,b]>0:
                    prev[b]=a; q.append(b)
        if end not in prev: break
        path=[]; b=end
        while b!=0: a=prev[b]; path.append((a,b)); b=a
        s=min(R[e] for e in path)
        for a,b in path: R[a,b]-=s; R[b,a]+=s
        M+=s
    offsets=[0]*m
    pieces=[[] for _ in w]
    for i in range(n):
        off=0
        for j in range(m):
            if (i,j) not in E: continue
            z=C[i+1,n+1+j]-R[i+1,n+1+j]
            assert z>=0
            if z:
                pieces[i].append((off,off+z,j,offsets[j]))
                off+=z; offsets[j]+=z
        assert off<=w[i]
    assert sum(offsets)==M and all(a<=b for a,b in zip(offsets,v))
    return M,pieces

def replace(pieces,i,r):
    for a,b,j,t in pieces[i]:
        if a<=r<b: return j,t+r-a
    return None

def explicit_max(w,v,E):
    """Independent Kuhn augmenting matching on expanded domain, small tests only."""
    X=[(i,r) for i,a in enumerate(w) for r in range(a)]
    Y=[(j,s) for j,b in enumerate(v) for s in range(b)]
    owner={}
    def augment(x,seen):
        for y in Y:
            if (x[0],y[0]) in E and y not in seen:
                seen.add(y)
                if y not in owner or augment(owner[y],seen):
                    owner[y]=x; return True
        return False
    return sum(augment(x,set()) for x in X)

def hall_deficit(w,v,E):
    return max(sum(x for x,inc in zip(w,I) if inc)-
               sum(a for j,a in enumerate(v) if any(inc and (i,j) in E for i,inc in enumerate(I)))
               for I in product((0,1),repeat=len(w)))

def check_router(w,v,E):
    M,pieces=route(w,v,E)
    assert M==explicit_max(w,v,E)==sum(w)-hall_deficit(w,v,E)
    seen=set()
    for i,a in enumerate(w):
        for r in range(a):
            y=replace(pieces,i,r)
            if y is not None:
                j,s=y
                assert (i,j) in E and 0<=s<v[j] and y not in seen
                seen.add(y)
    assert len(seen)==M

def mixed_rank(bits, radices):
    assert len(bits)==len(radices)
    r=0
    for b,k in zip(bits,radices):
        assert 0<=b<k
        r=r*k+b
    return r

def mixed_unrank(r,radices):
    out=[]
    for k in reversed(radices):
        r,b=divmod(r,k); out.append(b)
    assert r==0
    return tuple(reversed(out))

def radices(labels,side):
    return tuple(2 if b==side else 1 for b in labels)

def native_count(labels,side):
    return 1<<sum(b==side for b in labels)

def joint_replace(labels,digits,side=0):
    """Preserve complete boundary labels, route global rank, explicit exception."""
    r=mixed_rank(digits,radices(labels,side))
    if r>=native_count(labels,1-side): return None
    return mixed_unrank(r,radices(labels,1-side))

def all_views(n,side):
    for labels in product((0,1),repeat=n):
        for digits in product(*(range(k) for k in radices(labels,side))):
            yield labels,digits

def overlap(n):
    return sum(comb(n,k)*(1<<min(k,n-k)) for k in range(n+1))

class DFA:
    """Binary deterministic finite automaton, length-specific DP rank/unrank."""
    def __init__(self,n,states,start,transition,accept):
        self.n,self.start,self.transition=n,start,transition
        self.C=[{s:int(accept(s)) for s in states}]
        for l in range(1,n+1):
            self.C.append({s:sum(self.C[l-1][transition(s,b)] for b in (0,1)) for s in states})
    @property
    def count(self): return self.C[self.n][self.start]
    def rank(self,w):
        assert len(w)==self.n
        r=0; s=self.start
        for i,b in enumerate(w):
            assert b in (0,1)
            if b:r+=self.C[self.n-i-1][self.transition(s,0)]
            s=self.transition(s,b)
        assert self.C[0][s]
        return r
    def unrank(self,r):
        assert 0<=r<self.count
        s=self.start; w=[]
        for i in range(self.n):
            c=self.C[self.n-i-1][self.transition(s,0)]
            b=int(r>=c)
            if b:r-=c
            w.append(b);s=self.transition(s,b)
        assert r==0 and self.C[0][s]
        return tuple(w)

def weight_dfa(n,k):
    states=list(range(k+2))
    return DFA(n,states,0,lambda s,b:min(k+1,s+b),lambda s:s==k)

def run():
    rng=Random(194)
    t=perf_counter()
    edges=list(product(range(3),repeat=2))
    weights=[(2,1,1),(1,2,1),(1,1,2)]
    checked=0
    for mask in range(512):
        E={e for i,e in enumerate(edges) if mask>>i&1}
        for w in weights:
            for v in weights:
                check_router(w,v,E);checked+=1
    for _ in range(1000):
        N=rng.randrange(1,12)
        w=[0]*4;v=[0]*4
        for i in range(N):w[rng.randrange(4)]+=1;v[rng.randrange(4)]+=1
        E={(i,j) for i,j in product(range(4),repeat=2) if rng.randrange(2)}
        check_router(w,v,E);checked+=1
    print('Class routing: expanded matching + Hall + interval image checks:',checked)
    K=1<<256
    w=[K,K,K+1];v=[K-1,K+1,K+1]
    E={(0,0),(0,1),(1,0),(1,1),(1,2),(2,2)}
    M,P=route(w,v,E)
    assert M==sum(w)==sum(v)
    print('Large weighted flow: 6 class vertices, 6 edges, perfectly routed',M,'histories')
    tests=0;balanced=0
    for n in range(1,9):
        targets=set()
        for lab,x in all_views(n,0):
            y=joint_replace(lab,x)
            if y is not None:
                assert (lab,y) not in targets
                targets.add((lab,y))
                assert joint_replace(lab,y,1)==x
            if n%2==0 and sum(lab)==n//2:
                assert y is not None; balanced+=1
            tests+=1
        assert len(targets)==overlap(n)
    print('Mixed radix: exhaustive histories',tests,'balanced exact histories',balanced)
    for n in (2,8,32,128,256):
        M=overlap(n)
        local=Fraction(2**n,3**n)
        joint=Fraction(M,3**n)
        assert joint>=local
        print(f'Product n={n}: component success={float(local):.9g}, joint optimal success={float(joint):.9g}')
    n=256
    B=comb(n,n//2)
    N=B*(1<<(n//2))
    print('Balanced n=256: boundary labels=',B,'histories=',N, 'count bit length=',N.bit_length())
    for _ in range(2000):
        l=[0]*(n//2)+[1]*(n//2); rng.shuffle(l)
        lab=tuple(l)
        x=tuple(rng.randrange(k) for k in radices(lab,0))
        y=joint_replace(lab,x)
        assert y is not None and joint_replace(lab,y,1)==x
    print('Balanced n=256: roundtrip sample checks 2000')
    count=0
    for n in range(1,10):
        for k in range(n+1):
            A,B=weight_dfa(n,k),weight_dfa(n,n-k)
            assert A.count==B.count==comb(n,k)
            for r in range(A.count):
                assert A.rank(A.unrank(r))==B.rank(B.unrank(r))==r
                count+=1
    print('DFA source/target rank-unrank paired checks:',count)
    A,B=weight_dfa(256,85),weight_dfa(256,171)
    assert A.count==B.count==comb(256,85)
    for _ in range(1000):
        r=rng.randrange(A.count)
        assert A.rank(A.unrank(r))==B.rank(B.unrank(r))==r
    print('DFA n=256: exact count',A.count,'sample paired rank-unrank checks 1000')
    for f in product((0,1),repeat=2):
        for g in product((0,1),repeat=2):
            assert sum(f[a]==b and g[b]==a for a,b in product((0,1),repeat=2))<=2
    print('Local access obstruction: all 16 deterministic strategy pairs checked')
    print('Elapsed seconds (diagnostic only):',round(perf_counter()-t,3))

if __name__=='__main__':run()
