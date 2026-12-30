"""Finite cross-checks. These do not replace the universal proofs."""
from math import comb, gcd, prod, factorial, sin, pi
def prime(p): return p>=2 and all(p%d for d in range(2,int(p**.5)+1))
def flip(n):
    s=1
    d=2
    while n>1:
        if not n%d:
            s=-s
            n//=d
        else: d+=1
    return s
def chi53(n):
    return {0:0,1:1,52:-1}[pow(n,26,53)]
def check(e):
    if not e: raise ArithmeticError('Example failed')
for n in range(4097):
    z=(comb(n,1)%2)*(-1)**comb(n,2)
    check(z==[0,1,0,-1][n%4] and abs(z-sin(pi*n/2))<1e-11)
print('Four-cycle, selection formula, sine at 0 through 4096 agree.')
for M,s in [(4,lambda n:[0,1,0,-1][n%4]),(53,chi53)]:
    check(all(s(m*n)==s(m)*s(n) for m in range(1,M+1) for n in range(1,M+1)))
    check(all((s(n)!=0)==(gcd(n,M)==1) for n in range(1,M+1)))
    check(len({tuple(s(n+t) for t in range(M)) for n in range(1,M+1)})==M)
    print('Complete product table and',M,'different continuations verified for modulus',M)
check([chi53(n) for n in (2,3,5,7)]==[-1,-1,-1,1])
for m in range(1,91):
    for n in range(1,91): check(flip(m*n)==flip(m)*flip(n))
print('Prime-flip products verified through 90 by 90. Character 53 agrees at 2,3,5 and differs at 7.')
for K in range(1,11):
    step=factorial(K)
    p=next(1+a*step for a in range(1,1000) if prime(1+a*step))
    check(all(p%m==1%m for m in range(1,K+1)))
    print('Bound',K,'witness',p)
