"""Finite comparisons for Addendum 208, tagged records and clocks.
Run with Python 3.9+ using only the standard library. No network or inputs.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from math import prod

def require(ok, what):
    if not ok:
        raise ArithmeticError(what)

def cut_counts(data, sizes):
    m=len(sizes)
    w=[len({row[:i]+row[i+1:] for row in data}) for i in range(m)]
    total=sum(w)
    U=[Q(sum(w[:k]),total) for k in range(m+1)]
    K=[Q(len(data),count) for count in w]
    D=[U[i+1]-U[i] for i in range(m)]
    F=[sizes[i]*D[i] for i in range(m)]
    require(all(k*d==Q(len(data),total) for k,d in zip(K,D)),'mean times increment')
    fractions=[k/n for k,n in zip(K,sizes)]
    require((len(set(fractions))==1)==(len(set(F))==1),'availability iff')
    return w,K,D,F

def direct_forest(sizes):
    # Enumerate each directed choice independently. Edges have distinct labels.
    m=len(sizes)
    choices=[[(i-1,a) for a in range(sizes[i-1])]+
             [(i+1,a) for a in range(sizes[i])] for i in range(1,m)]
    counts=[0]*m
    for arrows in product(*choices):
        roots=[0]
        for i in range(1,m):
            j=i
            seen=set()
            while j not in (0,m) and j not in seen:
                seen.add(j)
                j=arrows[j-1][0]
            if j not in (0,m):
                break
            roots.append(j)
        if len(roots)==m:
            roots.append(m)
            require(roots==sorted(roots),'ordered roots')
            counts[roots.index(m)-1]+=1
    return counts

def forest():
    tested=0
    for m in range(1,6):
        for sizes in product((1,2,3),repeat=m):
            got=direct_forest(sizes)
            expected=[prod(sizes)//n for n in sizes]
            require(got==expected,'two-boundary counts')
            tested+=1
    print('Two-boundary assignments: %d exact enumerations'%tested)
    n=(2,3,6)
    print('  n =',n,' W =',direct_forest(n))

def domains():
    # All nonempty joint domains of three binary gaps, including restricted marginals.
    rows=list(product((0,1),repeat=3))
    passed=0
    for bits in range(1,256):
        x=[r for i,r in enumerate(rows) if (bits>>i)&1]
        w,k,d,f=cut_counts(x,(2,2,2))
        passed+=1
    print('Mean-extension identity and iff: %d joint domains'%passed)
    # Six binary marks. Full and partial parity have identical 1-, 2-, 3-way counts.
    for n in [(2,)*6,(2,4,6,8,10,12)]:
        rows=list(product(*(range(k) for k in n)))
        X=[r for r in rows if sum(r)%2==0]
        Y=[r for r in rows if (r[0]+r[1]+r[4]+r[5])%2==0]
        require(len(X)==len(Y)==prod(n)//2,'joint size')
        for size in (1,2,3):
            for I in combinations(range(6),size):
                def marginal(Z):
                    return Counter(tuple(r[i] for i in I) for r in Z)
                require(marginal(X)==marginal(Y),'low-order comparisons')
        print('Matched parity domains, sizes',n)
        for label,data in [('all six',X),('outer four',Y)]:
            w,k,d,f=cut_counts(data,n)
            require((len(set(f))==1)==(label=='all six'),'correlated example')
            print(' ',label, 'W =',w,' n_i W_i =',[a*b for a,b in zip(n,w)])
            # Tensor an identical two-mark, seven-position clock with either domain.
            C=Counter((b-a)%7 for a in range(7) for b in range(7))
            for h in range(8):
                theta=len(data)*sum(C[i] for i in range(h))
                for i in range(6):
                    # Each partial assignment retains both marks.
                    k_patch=Q(theta,49*w[i])
                    require(k_patch*d[i]==Q(h,7)*Q(len(data),sum(w)), 'shared reference')

def ticks():
    for weights in [(18,12,6),(32,)*6,(32,32,16,16,32,32)]:
        Z=sum(weights)
        for left,right in [(1,3),(3,1),(4,7),(6,6)]:
            for j in range(len(weights)+1):
                tagged=sum(w*(right if i<j else left) for i,w in enumerate(weights))
                U=Q(sum(weights[:j]),Z)
                require(Q(tagged,Z)==(1-U)*left+U*right,'tick mixing')
    for i,j in product(range(1,11),repeat=2):
        require((i+j)**2+ (i-j)**2 == 2*(i*i+j*j),'quadratic clock')
    print('Tick interpolation and quadratic clock controls passed.')

def opening():
    from checks import explicit_layer, pair
    V=explicit_layer(2,1)
    require(set(V)==set(product((-1,0,1),repeat=3))-{(0,0,0)},'opening')
    for u in V:
        s=Counter(pair(u,v) for v in V)
        require(s=={1:13,-1:13},'opposite pairs')
    require(len(V)**6//2==154457888,'six-shell count')
    print('26 labels, 13 of each sign for each partner. Six-shell total 154457888.')
    for ctrl in [True,False]:
        w=[32 if ctrl or i not in (2,3) else 16 for i in range(6)]
        Z=sum(w)
        delta=[Q(v,Z) for v in w]
        require(sum(delta)==1 and all(Q(32,v)*u==Q(32,Z) for v,u in zip(w,delta)),'six signs')
        print("Binary control: W",w,"Z",Z,"K times step",Q(32,Z))

if __name__=='__main__':
    opening()
    forest()
    domains()
    ticks()
