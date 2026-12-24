"""R²D 198 independent numerical diagnostics (Python 3, NumPy)."""
from functools import lru_cache
from itertools import product
import math
import numpy as np

checks=0
for m in range(1,9):
    ws=[math.comb(2*m,m+k) for k in range(-m,m+1)]
    B=math.comb(2*m,m)
    for d in (1,2,3):
        for q in (2,3,4,5,7):
            exact=sum(q*math.prod(t)>=B**d for t in product(ws,repeat=d))
            u=ws[m:]
            compressed=sum(math.prod(1 if i==0 else 2 for i in ids)
                for ids in product(range(m+1),repeat=d)
                if q*math.prod(u[i] for i in ids)>=B**d)
            assert exact==compressed
            checks+=1
print(f"{checks} exact integer threshold-count checks passed.")

# For finite large m, accumulate logarithms of the exact binomial ratios.
# Integer comparisons at rational thresholds are distinct from this floating
# threshold procedure; no claim of exact arithmetic is made for the latter.
@lru_cache(None)
def prep(m):
    j=np.arange(1,m+1,dtype=float)
    logs=np.r_[0.,np.cumsum(np.log((m+j)/(m-j+1)))]
    pref=np.r_[1,1+2*np.arange(1,m+1)]
    return logs,pref

def N2(m,s):
    if s<0: return 0
    l,pref=prep(m)
    n=np.searchsorted(l,s,side='right')
    z=np.searchsorted(l,s-l[:n],side='right')-1
    return int(2*pref[z].sum()-pref[z[0]])

def N3(m,s):
    l,_=prep(m)
    n=np.searchsorted(l,s,side='right')
    return sum((1 if i==0 else 2)*N2(m,s-l[i]) for i in range(n))

print("s=1: m, area, circumference, volume, surface")
for m in (64,256,1024,4096,16384):
    w=m**(-.25)
    circ=(N2(m,(1+w/2)**2)-N2(m,(1-w/2)**2))/m/w
    surf=(N3(m,(1+w/2)**2)-N3(m,(1-w/2)**2))/m**1.5/w
    print(m,*(f"{x:.6f}" for x in (N2(m,1)/m,circ,N3(m,1)/m**1.5,surf)))
print("limits", math.pi,2*math.pi,4*math.pi/3,4*math.pi)

print("phase experiment: m, max timing error, max total relative error, max eccentricity spread")
for m in (256,1024,4096,16384):
    err=[]; totals=[]; spreads=[]
    for a in (.5,1.,2.,4.):
        R=math.sqrt(a); width=m**(-.25)
        shell=(N2(m,(R+width/2)**2)-N2(m,(R-width/2)**2))/m/width
        L=max(1,round(math.sqrt(m)*shell/2))
        vals=[]
        for e in (0.,.3,.7,.9):
            edges=np.linspace(0,2*math.pi,L+1)
            E=(edges[:-1]+edges[1:])/2
            w=np.array([N2(m,t) for t in a*(1-e*np.cos(E))],dtype=np.int64)
            cdf=np.r_[0,np.cumsum(w)/w.sum()]
            target=(edges-e*np.sin(edges))/(2*math.pi)
            err.append(np.max(np.abs(cdf-target)))
            total=w.sum()/m**1.5
            vals.append(total)
            totals.append(abs(total/(math.pi**2*a**1.5)-1))
        spreads.append((max(vals)-min(vals))/np.mean(vals))
    print(m,*(f"{x:.8g}" for x in (max(err),max(totals),max(spreads))))

E=np.linspace(0,2*math.pi,20001); mid=(E[:-1]+E[1:])/2
e=.8; target=(E-e*np.sin(E))/(2*math.pi)
print("Inherited Gaussian mass countercomparison: a, max timing discrepancy")
for a in (.1,1,4):
    q=a*(1-e*np.cos(mid))
    w=-np.expm1(-q)
    print(a, f"{np.max(np.abs(np.r_[0,np.cumsum(w)/w.sum()]-target)):.8g}")
