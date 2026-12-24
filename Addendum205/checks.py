"""Independent finite checks for the arithmetic count model. Python stdlib only."""
from math import gcd, isqrt
from collections import defaultdict, Counter
from itertools import combinations

def sieve(N):
    mu=[0]*(N+1); mu[1]=1
    sp=[0]*(N+1); primes=[]
    for n in range(2,N+1):
        if sp[n]==0:
            sp[n]=n; primes.append(n); mu[n]=-1
        for p in primes:
            m=p*n
            if m>N: break
            sp[m]=p
            if n%p==0: break
            mu[m]=-mu[n]
    return mu,primes

def sign(n):
    v=1; p=2
    while p*p<=n:
        if n%p==0:
            n//=p; v=-v
            if n%p==0: return 0
        p+=1 if p==2 else 2
    return -v if n>1 else v

def selected(N,primes):
    P=1;k=0
    while k+1<len(primes) and P*primes[k]*primes[k+1]<=N:
        P*=primes[k];k+=1
    return P,primes[:k]

def states(N):
    m=isqrt(N)
    return sorted(set(range(1,m+1))|{N//j for j in range(1,m+1)})

def carry(N,ps):
    V=states(N)
    assert len(V)<=2*isqrt(N)
    A={0:0,**{v:1 for v in V}}
    for q in ps:
        old=A;A={0:0}
        for v in V: A[v]=old[v]+A[v//q]
    D={0:0};C={0:0}
    for v in V:
        loss=0;j=2
        while j<=v:
            t=v//j; last=v//t
            loss+=(last-j+1)*D[t];j=last+1
        C[v]=loss; D[v]=A[v]-loss
    return V,A,D,C

# Verify actual signed divisor closures, and the restricted incidence/carry identity.
mu,primes=sieve(1_000_000)
ref_checks=0
for P in (1,2,6,30,210,2310):
    for m in range(1,1001):
        s=sum(mu[b] for b in range(1,m+1) if m%b==0 and gcd(b,P)==1)
        v=m
        for q in primes:
            if q>P:break
            if P%q==0:
                while v%q==0:v//=q
        assert s==(v==1)
        ref_checks+=1
print('Restricted signed divisor identities:',ref_checks)
# Sharp renewal witnesses in the larger arithmetic progression (phase 1).
for P,q,n in [(1,2,1),(2,3,29),(6,5,3031),(30,7,8311),(210,11,602911),(2310,13,3899281)]:
    assert gcd(n,P)==1 and P%q!=0
    row=[sign(n+j*P) for j in range(q*q)]
    assert all(row[:-1]) and row[-1]==0 and (n+(q*q-1)*P)%(q*q)==0
    print('Renewal witness:',P,q,n,Counter(row),'signed=',sum(row))
# Verify the quotient architecture and the exact carry at all quotient states.
print('N, monitored P, states, smooth incidence, receiving signed, carry')
transport_checks=0; direct_checks=0
for N in (1000,10000,100000,1000000,10000000):
    P,ps=selected(N,primes);q=primes[len(ps)]
    V,A,D,C=carry(N,ps)
    _,A1,D1,C1=carry(N,ps+[q])
    for v in V:
        for X,Y in [(A,A1),(D,D1),(C,C1)]:
            z=v; total=0
            while z:
                total+=X[z];z//=q
            assert total==Y[v]
            transport_checks+=1
    if N<=len(mu)-1:
        s=0; profiles=defaultdict(lambda:[0,0])
        for b in range(1,N+1):
            if gcd(b,P)==1:s+=mu[b]
            if b in D:
                assert D[b]==s
                direct_checks+=1
            if mu[b]:
                a=gcd(b,P)
                profiles[a][int(mu[b]<0)]+=1
        assert len(profiles)==2**len(ps)
        assert all(a>0 and b>0 for a,b in profiles.values())
        assert A[N]==sum(mu[b]*(N//b) for b in range(1,N+1) if gcd(b,P)==1)
    print(N,P,len(V),A[N],D[N],C[N])
print('Direct quotient-state comparisons:',direct_checks)
print('Prime transport checks:',transport_checks)
# Concentration and quotient antichain; direct signed response norms.
print('N, states, M, absolute quotient imbalance, number of large primes')
anti=0
for N in (100,1000,10000,100000,1000000):
    B=defaultdict(int)
    for d in range(1,N+1):
        v=N//d
        B[v]+=mu[d]
        assert N//(2*d)<v  # extending by a proper multiple leaves positive cell
        anti+=1
    L=sum(N//2<p<=N for p in primes)
    print(N,len(B),sum(B.values()),sum(map(abs,B.values())),L)
    assert sum(B.values())==sum(mu[1:N+1])
    if N==100:
        Q=[p for p in primes if N//2<p<=N]
        weights=defaultdict(int)
        for k in range(len(Q)+1):
            for A in combinations(Q,k):
                prod=1
                for p in A:prod*=p
                weights[N//prod]+=(-1)**k
        assert dict(weights)=={N:1,1:-L,0:L-1}
print('Quotient incomparability checks:',anti)
print('All finite checks passed.')
