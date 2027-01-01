"""Exact integer checks for the R²D / Ising research note. Python 3.10+.
No dependencies, no network. Optional reference CSV is read only AFTER calculation.
The graph is Z^3. Series truncation uses connected support (see the note).
Run: python3 pressure.py --order 12 --out computed12.csv [--reference authors.csv]
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
import csv, argparse, sys
from pathlib import Path
if not __debug__:
    raise RuntimeError("Checks require assertions. Do not use -O.")

def finite_tests():
    # The columns of the square are (0,1) and (2,3).
    joint = Counter((int(i < 2)+int(j < 2), 5+int((i^j)==3)) for i,j in combinations(range(4),2))
    assert joint=={(0,5):1, (1,5):2,(1,6):2,(2,5):1}
    print("Six states. Left count x half-boundary:",sorted(joint.items()))
    # Four-cycle. Even exact triples need not identify conditional adjacency.
    ring=[(0,1),(1,2),(2,3),(3,0)]
    W0=[2**(5-sum(((s>>i)^(s>>j))&1 for i,j in ring)) for s in range(16)]
    W1=[W0[s]+(-1)**s.bit_count() for s in range(16)]
    assert min(W1)>0
    for bit in [1,2,4,8]:
        for s in range(16):
            if not (s&bit):assert W0[s]+W0[s|bit]==W1[s]+W1[s|bit]
    assert W0[0]*W0[5]==W0[1]*W0[4]
    assert (W1[0]*W1[5],W1[1]*W1[4])==(99,49)
    print("Four-cycle: all triple marginals agree. Opposite ratios 1 and 99/49.")
    # Enumeration on a 2x2x2 cube, uniform site factor 3 and pair factor 2.
    verts=range(8)
    edges=[(i,j) for i,j in combinations(verts,2) if (i^j).bit_count()==1]
    W=[3**s.bit_count()*2**sum((s>>i&1)*(s>>j&1) for i,j in edges) for s in range(256)]
    found=[]
    for i,j in combinations(verts,2):
        a,b=1<<i,1<<j
        factors=set()
        for s in range(256):
            if s & (a|b): continue
            den=W[s|a]*W[s|b]
            num=W[s]*W[s|a|b]
            assert num%den==0
            factors.add(num//den)
        assert len(factors)==1
        if factors!={1}:
            assert factors=={2}
            found.append((i,j))
    assert found==edges
    print("Recovery test: 12 edges found in all 28 pair tests x 64 backgrounds.")
    # Face counterexample. Count the odd faces. Every EVEN face has two labels.
    def plus(a,b):return tuple(x+y for x,y in zip(a,b))
    basis=[(1,0,0),(0,1,0),(0,0,1)]
    faces=[]
    for x in product(range(-1,3),repeat=3):
        for a,b in combinations(basis,2):
            faces.append({x,plus(x,a),plus(x,b),plus(plus(x,a),b)})
    def reads(S):
        boundary=sum(plus(x,tuple(k*t for t in d)) not in S
                     for x in S for d in basis for k in (-1,1))
        odd=sum(len(S&f)%2 for f in faces)
        return len(S),boundary,odd
    diag=reads({(0,0,0),(1,1,0)})
    far=reads({(0,0,0),(2,0,0)})
    straight=reads({(0,0,0),(1,0,0),(2,0,0)})
    elbow=reads({(0,0,0),(1,0,0),(0,1,0)})
    assert (diag,far)==((2,12,22),(2,12,24))
    assert (straight,elbow)==((3,14,20),(3,14,22))
    print("Face counterexample (sites, boundary, odd faces):",straight,elbow)
    # Exact 7-phase filter via residue classes.
    assert min(q for q in range(1,9) if all(r%q!=0 for r in range(-6,7) if r))==7

def density(n):
    """A series dict (power of x,power of b) -> integer, x=t*y^3, b=1/y.
    For a root v the odds R satisfy R=x*b^k product_w(1+(b-1)*D_w).
    Delete v, boost earlier neighbors by b in the fixed neighbor order.
    D_w is their marked fraction. Return D_v = R/(1+R).
    """
    # A stride larger than twice the order gives unique coordinates in the ball.
    stride=4*n+9
    directions=(1,-1,stride,-stride,stride**2,-stride**2)
    @lru_cache(None)
    def dist(z):
        z=abs(z)
        a=(z+stride//2)//stride
        c=(a+stride//2)//stride
        return abs(z-a*stride)+abs(a-c*stride)+abs(c)
    @lru_cache(maxsize=100000)
    def root(depth,deleted,boosted):
        k=boosted.count(0)
        if depth==1:return {(1,k):1}
        R={(1,k):1}
        prior=list(boosted)
        for w in directions:
            if w in deleted:continue
            # The child needs only its own ball of radius depth-2.
            dead=tuple(sorted(u-w for u in deleted+(0,) if dist(u-w)<=depth-2))
            more=tuple(sorted(u-w for u in prior if dist(u-w)<=depth-2 and u!=0))
            D=root(depth-1,dead,more)
            prior.append(w)
            tmp=R.copy()
            for (i,j),a in R.items():
                if i>=depth: continue
                for (l,h),b in D.items():
                    if i+l>depth:continue
                    lo=(i+l,j+h)
                    hi=(i+l,j+h+1)
                    tmp[lo]=tmp.get(lo,0)-a*b
                    tmp[hi]=tmp.get(hi,0)+a*b
            R={k1:v for k1,v in tmp.items() if v}
        # triangular integer division (1+R)D = R
        ans=R.copy()
        for i in range(1,depth):
            for (l,h),v in list(ans.items()):
                if l!=i or not v: continue
                for (r,s),a in R.items():
                    if r+i>depth: continue
                    term=(r+i,s+h)
                    ans[term]=ans.get(term,0)-v*a
        return {key:v for key,v in ans.items() if v}
    D=root(n,(),())
    assert all(0<=j<=3*i for i,j in D)
    return {(i,3*i-j):c for (i,j),c in D.items()}

def coefficients(N, density_out=None):
    D=density(N)
    if density_out:
        with density_out.open("w", newline="") as out:
            w=csv.writer(out)
            w.writerow(("m","k","D_mk"))
            for m in range(1,N+1):
                for k in range(3*m+1):
                    w.writerow((m,k,D.get((m,k),0)))
    # z=t/(1+t)^2. Change variable in z*dF/dz by formal residues.
    # [z^n] zF' = [t^n](1+t)^(2n) * (t/(1+t)-D(t)).
    rows={}
    for n in range(1,N+1):
        values=[0]*(3*n+1)
        values[0]=comb(2*n-1,n-1)
        for (m,k),c in D.items():
            if m<=n:values[k]-=comb(2*n,n-m)*c
        # Exact division by (1-y)^n, one cumulative sum at a time.
        for _ in range(n):
            for i in range(1,len(values)):values[i]+=values[i-1]
            assert values.pop()==0
        assert len(values)==2*n+1 and values[-1]>0
        rows[n]=values
    return rows

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--order',type=int,default=10)
    parser.add_argument('--out',type=Path)
    parser.add_argument('--reference',type=Path)
    parser.add_argument("--density-out",type=Path)
    args=parser.parse_args()
    if args.order<1:parser.error('order must be positive')
    finite_tests()
    rows=coefficients(args.order,args.density_out)
    computed={(n,k):x for n,row in rows.items() for k,x in enumerate(row)}
    for n,row in rows.items():print(n,' '.join(map(str,row)))
    if args.out:
        with args.out.open('w',newline='') as out:
            w=csv.writer(out)
            w.writerow(('n','k','b_nk'))
            for (n,k),x in computed.items():w.writerow((n,k,x))
    if args.reference:
        with args.reference.open(encoding='utf-8-sig') as fh:
            ref={(int(r['n']),int(r['k'])):int(r['b_nk']) for r in csv.DictReader(fh)
                 if 1<=int(r['n'])<=args.order}
        assert ref.keys()==computed.keys()
        for pair,value in computed.items():assert ref[pair]==value,(pair,ref[pair],value)
        print('Verified',len(computed),'integer coefficients through order',args.order)
if __name__=='__main__': main()
