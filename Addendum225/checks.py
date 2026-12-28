"""Independent finite checks for What Counts the Returns? Standard library only."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import csv
if not __debug__:
    raise RuntimeError("Enable assertions")
rows = []
def record(what,cases,region):
    rows.append((what,cases,region))
    print("PASS.",cases,what)

# Addendum 214, with 00, 01, 10 and 11 encoded by 0, 1, 2 and 3.
Q = (0,1,3,2,3,1,3,2)
P = tuple(3-x for x in Q[2:]+Q[:2])
assert P == (0,1,0,2,0,1,3,2)
def complementary(x,y):
    return any(all(x[t]+y[(t+j)%8]==3 for t in range(8)) for j in range(8))
assert complementary(Q,P) and not complementary(Q,Q) and not complementary(P,P)
words = list(product((Q,P), repeat=4))
valid = [w for w in words if any(complementary(w[0],w[j]) and
    complementary(*(w[i] for i in range(1,4) if i!=j)) for j in range(1,4))]
assert len(valid)==6 and all(w.count(Q)==2 for w in valid)
for i in range(3):
    assert {t for t in range(5-i) if any(w[:i+t]==(Q,)*(i+t) for w in valid)}==set(range(3-i))
record("four-place assignments",len(words),"Q or its complement at each place")

# Every subset of threshold tests through six. Compare all answer vectors.
families=0
for end in range(1,7):
    for keep in product((0,1),repeat=end):
        tests=[(end,end-j-1) for j,v in enumerate(keep) if v]
        vectors={tuple(i+t>=B for B,t in tests) for i in range(end+1)}
        assert (len(vectors)==end+1)==all(keep)
        families+=1
record("threshold families",families,"all subsets through six")
checks=0
for B in range(1,41):
    for i in range(B):
        for j in range(i+1,B+1):
            assert i+B-j<B and j+B-j==B
            assert (i+2*B-j)//B==1 and (j+2*B-j)//B==2
            checks+=1
record("common continuations",checks,"every pair through B for B=1..40")

# A finite stable reading with K attainable states is specified, up to
# relabeling, by its transient mu and period p=K-mu. Directly test whether
# a state prescribes two different upper answers.
def reading(mu,p):
    return lambda n: n if n<mu else mu+(n-mu)%p
def decodes(low,high,b,nmax,offsets):
    decoder={}
    for n in range(nmax):
        for e in offsets:
            if decoder.setdefault(low(b*n+e), high(n))!=high(n):
                return False
    return True
tested=0
for K in range(1,33):
    for mu in range(K):
        r=reading(mu,K-mu)
        for b in range(2,13):
            # Past n=mu, the joint lower and upper readings repeat after p.
            assert decodes(r,r,b,K,(0,1)) == (K==1)
            tested+=1
odd=reading(0,2)
assert decodes(odd,odd,3,2,(0,)) and not decodes(odd,odd,3,2,(0,1))
record("same-rule group tests",tested,"1..32 states and widths 2..12")

# Independently enumerate all available offsets and candidate stable
# records up to the proposed optimum, then find the minimum by testing.
tested=0
for b,k in product(range(2,6),range(1,3)):
    B=b**k
    S=sorted(sum(e*b**r for r,e in enumerate(ds)) for ds in product((0,1),repeat=k))
    assert len(set(S))==2**k and S[-1]==(B-1)//(b-1)
    for allowed in [[0],S,range(B)]:
        M=max(allowed)
        winners=[]
        for K in range(1,M+3):
            for mu in range(K):
                r=reading(mu,K-mu)
                # n=0 asks no, then all n>0 ask yes. Once n>=max(1,mu)
                # another p whole groups repeat all those results.
                ok=decodes(r,lambda n:n>0,B,K+2,allowed)
                assert ok==(mu>M)
                if ok:
                    winners.append((K,mu))
                tested+=1
        assert winners==[(M+2,M+1)]
record("stable records for first-finish reports",tested,"widths 2..5, depths 1..2, three reporting schedules")
towers=0
for b,k in product(range(2,7),range(1,5)):
    M=(b**k-1)//(b-1)
    previous=M
    for level in range(k,0,-1):
        Mup=(b**(level-1)-1)//(b-1)
        assert previous==b*Mup+1
        assert decodes(reading(previous+1,1),reading(Mup+1,1),b,Mup+4,(0,1))
        previous=Mup
    assert previous==0 and M+2>=2**k+1
    towers+=1
record("nested constructions",towers,"widths 2..6 and depths 1..4")

ratios=0
for x,y,u,v in product(range(1,13),repeat=4):
    assert (y*u==v*x)==(Fraction(y,x)==Fraction(v,u))
    ratios+=1
record("ratio comparisons",ratios,"positive counts through 12")
C=lambda p,q:min(2,p*q)
cases=0
for p,q in product(range(0,151,3),range(101)):
    assert C(p,q)==C(2*p//3,q)==C(q,p)
    cases+=1
assert C(1,1)!=C(2,2)==C(3,3) and Fraction(2,3)!=1
record("truncated exchange cases",cases,"first count divisible by 3 through 150, second through 100")
cases=0
for a,b,c,d in product(range(1,11),repeat=4):
    F=lambda x,y:(Fraction(x*a,b),Fraction(y*c,d))
    p,q=F(b*d,b*d)
    assert (p,q)==(a*d,b*c)
    assert F(q,p)==(a*c,a*c)
    assert (a*c==b*d)==(Fraction(a,b)*Fraction(c,d)==1)
    cases+=1
record("balanced reference exchanges",cases,"four positive factors through 10")
path=Path(__file__).resolve().parent/'verification'/'checks.csv'
path.parent.mkdir(exist_ok=True)
with path.open('w',encoding='utf8',newline='') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(['check','cases','range'])
    w.writerows(rows)
