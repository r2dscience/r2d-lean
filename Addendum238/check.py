"""Independent checks for Three Modes and the Pauli Principle. Python 3.10+."""
from collections import Counter
from itertools import combinations, product
from math import comb

def require(ok):
    if not ok: raise AssertionError

def add(v,w,c=1):
    out=Counter(v)
    for t,b in w.items(): out[t]+=c*b
    return {t:a for t,a in out.items() if a}

def scale(k,v):
    return {t:k*a for t,a in v.items() if k*a}

edges={'X':(0,1),'x':(1,0),'Y':(1,2),'y':(2,1)}

def step(weight,v,k):
    i,j=edges[k]
    out=Counter()
    for t,a in v.items():
        b=weight(t,i,j)
        if b:
            s=list(t)
            s[i]-=1
            s[j]+=1
            out[tuple(s)]+=b*a
    return {t:a for t,a in out.items() if a}

def check_relations(weight,terms):
    for t in terms:
        v={t:1}
        def pair(a,b):
            return step(weight,step(weight,v,b),a)
        for i,k in enumerate(('X','Y')[:len(t)-1]):
            require(add(pair(k.lower(),k),pair(k,k.lower()),-1)==scale(t[i]-t[i+1],v))
        if len(t)==3:
            require(pair('x','Y')==pair('Y','x'))
            require(pair('y','X')==pair('X','y'))

def models():
    check_relations(lambda t,i,j:t[i],product(range(8),repeat=3))
    check_relations(lambda t,i,j:t[i]*(1-t[j]),product(range(2),repeat=3))
    for p in range(1,21):
        check_relations(lambda t,i,j:t[i]-max(0,sum(t)-p),product(range(p+1),repeat=2))
    print('PASS  Unlimited and binary examples. Two-mode caps 1 to 20.')
    # A naive cap makes the difference 4 rather than 1 at (2,1,0).
    capped=lambda t,i,j:t[i] if t[j]<2 else 0
    t={(2,1,0):1}
    def apply(v,k):return step(capped,v,k)
    require(add(apply(apply(t,'X'),'x'),apply(apply(t,'x'),'X'),-1)==scale(4,t))
    print('PASS  The truncated capacity-two count violates the reverse identity.')

def transfer(p,v,k):
    # A basis state consists of three spatial labels with p internal labels each.
    # Each complete mode occurs at most once. Sorting a changed wedge supplies its sign.
    i,j=edges[k]
    out=Counter()
    for t,a in v.items():
        for q in t:
            if q//p!=i:continue
            r=j*p+q%p
            if r in t:continue
            sign=(-1)**sum(min(q,r)<s<max(q,r) for s in t)
            dst=tuple(sorted(r if s==q else s for s in t))
            out[dst]+=a*sign
    return {t:b for t,b in out.items() if b}

def dot(v,w):return sum(a*w.get(t,0) for t,a in v.items())

def returns():
    for p in range(1,17):
        v={tuple(range(p+1)):1}
        def act(word,vec):
            for k in reversed(word):vec=transfer(p,vec,k)
            return vec
        u,w=act('YX',v),act('XY',v)
        if p==2:print('Two hidden labels, vectors in ordered modes A0,A1,B0,B1,C0,C1:',u,w)
        g=[[2*(p-1),p-1],[p-1,p]]
        for i,k in enumerate(('xy','yx')):
            for j,z in enumerate((u,w)):
                require(act(k,z)==scale(g[i][j],v))
                require(dot((u,w)[i],z)==g[i][j])
        require(g[0][0]*g[1][1]-g[1][0]*g[0][1]==p*p-1)
    print('PASS  Both routes and all four returns for hidden dimensions 1 to 16.')

def terms(blocks):
    # Extract multiplicities of LS terms by mixed finite differences on weights.
    weights=Counter({(0,0):1})
    for l,k in blocks:
        orbit=list(product(range(-l,l+1),[-1,1]))
        out=Counter()
        for occ in combinations(orbit,k):
            L=sum(r[0] for r in occ)
            s=sum(r[1] for r in occ)
            for (x,y),m in weights.items():out[x+L,y+s]+=m
        weights=out
    found={}
    for L,s in sorted(weights):
        if L<0 or s<0:continue
        c=weights[L,s]-weights[L+1,s]-weights[L,s+2]+weights[L+1,s+2]
        require(c>=0)
        if c:found[str(s+1)+'SPDFGH'[L]]=c
    return found,sum(weights.values())

def atom():
    examples=[
      ('1s2',[(0,2)],['1S'],1),
      ('1s2s',[(0,1),(0,1)],['1S','3S'],4),
      ('2p3p',[(1,1),(1,1)],['1S','3S','1P','3P','1D','3D'],36),
      ('2p2',[(1,2)],['1S','1D','3P'],15),
      ('2p3',[(1,3)],['4S','2D','2P'],20)]
    for name,blocks,expected,count in examples:
        result,size=terms(blocks)
        require(result==Counter(expected) and size==count)
        print('PASS ',name,sorted(result),'magnetic substates',size)
    for n in range(1,11):
        require(sum(2*(2*l+1) for l in range(n))==2*n*n)
    print('PASS  Spin-resolved shell capacities through n = 10.')

if __name__=='__main__':
    models()
    returns()
    atom()
