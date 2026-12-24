"""Native finite multiplicity comparisons for Addendum 200."""
import math
from fractions import Fraction
import numpy as np
from scipy.special import gammaln

for m in range(1, 101):
    assert Fraction(math.comb(2*m,m),math.comb(2*m,m+1)) == Fraction(m+1,m)
print("Exact elementary integer ratios: 100/100")
for m in range(2,31):
    for k in range(-m+1,m):
        W=lambda j: math.comb(2*m,m+j)
        assert Fraction(W(k)**2,W(k-1)*W(k+1)) == Fraction((m+k+1)*(m-k+1),(m+k)*(m-k))
print("Exact reciprocal integer ratios: 899/899")
for m in range(1,6):
    W={k:math.comb(2*m,m+k) for k in range(-m,m+1)}
    J=[(k,l) for k in W for l in W if 3*W[k]*W[l]>=W[0]**2]
    for R in (1,2,3):
        N=sum(R*W[k]*W[l]>=W[0]**2 for k,l in J)
        plus=math.prod(W[0] if R*W[k]*W[l]>=W[0]**2 else W[1] for k,l in J)
        ref=W[1]**len(J)
        assert Fraction(plus,ref)==Fraction(m+1,m)**N
print("Exact common-owner product ratios: 15/15")

def checks(m,s):
    j=np.arange(1,min(m,math.ceil(math.sqrt(2*m*s))+3)+1,dtype=float)
    q=np.r_[0,np.cumsum(np.log1p((2*j-1)/(m-j+1)))]
    freq=np.full(len(q),2,dtype=np.int64)
    freq[0]=1
    t=s-q[:,None]-q[None,:]
    idx=np.searchsorted(q,t,side="right")-1
    admitted=idx>=0
    k=idx[admitted]
    mult=(freq[:,None]*freq[None,:])[admitted]
    N=int(sum(mult))
    curv=.5*(np.log1p(1/(m+k))+np.log1p(1/(m-k)))
    step=np.log1p((2*k+1)/(m-k))
    w=freq*np.exp(-q)
    prefix=np.r_[0,np.cumsum(w)]
    idx2=np.searchsorted(q,s-q,side="right")
    log_tot=2*(m*math.log(4)-(gammaln(2*m+1)-2*gammaln(m+1)))
    relmass=math.exp(math.log(w@prefix[idx2])-log_tot)
    return (N/m, N*math.log1p(1/m), mult@curv,
            N*(math.log1p(1/m)+math.log1p(3/(m-1))),
            relmass,(mult@step)/math.sqrt(m))

for s in (1,2):
    print("s =",s)
    print("m | projected | elementary | reciprocal | two-step | relative assignment mass | one-sided total/sqrt(m)")
    for m in (64,256,4096,16384,262144):
        p,e,r,d,w,o=checks(m,s)
        print(m, *[f"{v:.9f}" for v in (p,e,r,d,w,o)])
    assert max(abs(p-math.pi*s),abs(e-math.pi*s),abs(r-math.pi*s)) < .001
    assert abs(d-4*math.pi*s) < .003
    assert abs(w-(1-math.exp(-s))) < .0001
    assert abs(o-4*math.pi*s**1.5/3) < .001
print("PASS: finite and high-resolution checks.")
