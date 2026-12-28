"""Independent integer checks for the signed agreement and shell comparisons."""
from itertools import product
from pathlib import Path
import csv
if not __debug__:
    raise RuntimeError('Enable assertions')
rows=[]
def record(name,cases,scope):
    rows.append((name,cases,scope))
    print("PASS.",cases,name)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))
def mul(k,a):
    return tuple(k*x for x in a)
def minus(a,b):
    return plus(a,mul(-1,b))
def Q(a):
    return 2*a[0]**2-dot(a,a)
def shell(a):
    return a[0]>=0 and Q(a)==0
def record4(d):
    a,b,c,e=d
    return (a+b+c+e,a+b-c-e,a-b+c-e,a-b-c+e)
def reverse(p):
    return (p[0],-p[1],-p[2],-p[3])
def boost(p):
    t=p[0]
    s=sum(p[1:])
    return (7*t-4*s,*(x+2*s-4*t for x in p[1:]))
def hopf(h):
    a,b,c,d=h
    return (dot(h,h),2*(a*c+b*d),2*(a*d-b*c),a*a+b*b-c*c-d*d)
def hopf_det(h,k):
    a,b,c,d=h
    e,f,g,j=k
    return 4*((a*g-b*j-c*e+d*f)**2+(a*j+b*g-c*f-d*e)**2)
def split(p):
    t,*v=p
    if t>=0 and Q(p)==0:
        return 1,p,(0,0,0,0),1
    e=next(e for e in ((1,0,0),(0,1,0),(0,0,1),(0,0,-1)) if dot(e,v)!=t)
    s=t-dot(e,v)
    L=(1,*e)
    w=minus(mul(2*s,p),mul(Q(p),L))
    a=mul(abs(Q(p)),L)
    if s<0:
        assert Q(p)<0
        return -2*s,a,w,-1
    return 2*s,w,a,1 if Q(p)>0 else -1

count=0
for d in product(range(9),repeat=4):
    m=record4(d)
    T=m[0]
    A=dot(d,d)
    U=T*T-A
    assert record4(m)==mul(4,d)
    assert Q(m)==2*(U-A)==dot(m,reverse(m))
    if T:
        assert A<=T*T<=4*A
        assert (Q(m)>0)==(2*T*T>4*A) and (Q(m)==0)==(2*T*T==4*A)
    count+=1
record("four-cell profiles",count,"entries 0..8 inclusive")
cases=0
for d in product(range(3),repeat=4):
    for f in product(range(3),repeat=4):
        assert dot(record4(d),record4(f))==4*dot(d,f)
        cases+=1
record("ordered profile pairs",cases,"entries 0..2 inclusive")
frames=timelike=spacelike=boundary=0
for p in product(range(-6,7),repeat=4):
    t,*v=p
    r=dot(v,v)
    q=Q(p)
    assert Q(boost(p))==q
    assert reverse(boost(reverse(boost(p))))==p
    if q>=0 and t>=0: assert boost(p)[0]>=0
    frames+=1
    if q>=0 and t<0: continue
    k,a,b,sign=split(p)
    assert k>0 and shell(a) and shell(b)
    assert mul(k,p)==plus(a,mul(sign,b))
    if q<0:
        spacelike+=1
        c=2*abs(t)+2
        for j in (-1,0,1):
            u=(c*r,*mul(-c*t-j,v))
            assert Q(u)>0 and u[0]>0 and dot(p,u)==-j*r
    elif q>0: timelike+=1
    else: boundary+=1
record("integer change of reference and inverse",frames,"four coordinates from -6 to 6")
record("strictly forward shell decompositions",timelike,"four coordinates from -6 to 6")
record("shell differences and exact order reversals",spacelike,"four coordinates from -6 to 6")
record("forward boundary including empty",boundary,"four coordinates from -6 to 6")
L=list(product(range(-1,2),repeat=4))
for h,k in product(L,L):
    a,b=hopf(h),hopf(k)
    assert shell(a) and shell(b)
    assert Q(plus(a,b))==hopf_det(h,k)==-Q(minus(a,b))
record("ordered Hopf pairs",len(L)**2,"every planar entry from -1 to 1")
a,b=hopf((2,0,1,1)),hopf((2,0,1,-1))
assert plus(a,b)==(12,8,0,4) and minus(a,b)==(0,0,8,0)
assert Q(plus(a,b))==64==-Q(minus(a,b))
assert plus(plus(a,hopf((1,-1,1,0))),hopf((0,0,1,0)))==record4((6,2,2,0))
# Full ten-entry catalogue at these margins, including the third alternative.
catalogue=[(u,8-u,8-u,u-6) for u in (6,7,8)]
assert [Q(record4(d)) for d in catalogue]==[24,-8,-72]
for k in range(37):
    ref=(63,-k,-k,-k)
    assert Q(ref)>0
    raw=record4(ref)
    for j,d in enumerate(catalogue):
        value=dot(d,raw)
        assert dot(record4(d),ref)==value
        if j==0: assert value>0
        if j==1: assert (value==0)==(k==35) and (value<0)==(k==36)
record("fixed-margin comparisons",37*len(catalogue),"all three records at each setting")
# All subsets of a tiny symmetric domain, checked directly.
D=[(1,0,0,0),(1,1,0,0),(1,-1,0,0),(1,1,1,0),(1,-1,-1,0),
   (2,1,0,1),(2,-1,0,-1),(0,0,0,0),(-1,0,0,0)]
largest={p for p in D if p[0]>=0 and Q(p)>=0}
accepted=[]
for pattern in product((False,True),repeat=len(D)):
    K={p for p,j in zip(D,pattern) if j}
    if all(p[0]>=0 and reverse(p) in K for p in K) and all(dot(x,y)>=0 for x,y in product(K,K)):
        accepted.append(K)
assert largest in accepted and all(K<=largest for K in accepted)
record("candidate families",2**len(D),"all subsets of the nine specified reports")
path=Path(__file__).resolve().parent/'verification'/'checks.csv'
path.parent.mkdir(exist_ok=True)
with path.open('w',encoding='utf8',newline='') as stream:
    w=csv.writer(stream,lineterminator='\n')
    w.writerow(['test','cases','range'])
    w.writerows(rows)
