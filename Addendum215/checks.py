"""Pure Python cross-checks. No network, external observations or packages required."""
import csv, math as m
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
from itertools import product
from pathlib import Path
root=Path(__file__).resolve().parent/'verification'
root.mkdir(exist_ok=True)
if not __debug__:raise RuntimeError('Run without -O')
def save(name, header, rows):
    with (root/name).open("w",encoding="utf8",newline="") as f:
        w=csv.writer(f,lineterminator='\n'); w.writerow(header);w.writerows(rows)
def check(x,y,tol=1e-10):
    assert abs(x-y)<tol,(x,y)
def pair(k,n):
    K=sum(k); M=sum(n)
    z=[F(a*a,b) for a,b in zip(k,n)]
    P=[F(a,K) for a in k]
    U=[F(b,M) for b in n]
    H=[x/sum(z) for x in z]
    B=K*K/(M*sum(z))
    assert F(0)<B<=1
    assert all(B*p*p==u*h for p,u,h in zip(P,U,H))
    return B,H
def finite():
    count=0
    for n in product(range(1,5),repeat=3):
        for k in product(range(5),repeat=3):
            if not sum(k):continue
            B,H=pair(k,n)
            j=0
            while j<2:
                l=1-j
                u,v=n[j],n[l];a,b=k[j],k[l]
                after=F(a*a,u)+F(b*b,v)
                before=F((a+b)**2,u+v)
                assert after-before==F((a*v-b*u)**2,u*v*(u+v))
                j+=1
            count+=1
    for k in product(range(5),repeat=4):
        plus=sum((a+b)**2 for a in k for b in k)
        minus=sum((a-b)**2 for a in k for b in k)
        K=sum(k);Q=sum(a*a for a in k)
        assert plus+minus==4*len(k)*Q and plus-minus==4*K*K
        if K:
            B=F(K*K,len(k)*Q)
            assert F(plus,plus+minus)==(1+B)/2 and F(minus,plus+minus)==(1-B)/2
    print("625 finite tables passed the two-share identity.")
    B,H=pair([80]*4,[4,10,16,10])
    assert B==F(32,41) and H==[F(i,41) for i in [20,8,5,8]]
    print(count,"ordered three-cell examples passed. Four-class example",B,H)
def anomaly(u,e,sign):
    # sign=1 gives the Kepler clock. sign=-1 reverses the residence bias.
    if u==0 or u==1: return m.tau*u
    lo=0.;hi=m.tau
    for _ in range(60):
        mid=(lo+hi)/2
        if mid-sign*e*m.sin(mid)<m.tau*u:lo=mid
        else:hi=mid
    return (lo+hi)/2
def orbit(e,M,sign):
    E=[anomaly(k/M,e,sign) for k in range(M+1)]
    j=m.sqrt(1-e*e)
    # Unwrapped focus angle computed from the ellipse, separately from pairing.
    phi=[m.atan2(j*m.sin(z),m.cos(z)-e)%m.tau for z in E]
    phi[0]=0;phi[-1]=m.tau
    P=[(z-y)/m.tau for y,z in zip(E,E[1:])]
    V=[(z-y)/m.tau for y,z in zip(phi,phi[1:])]
    c=m.fsum(x*x for x in P)
    H=[x*x/c for x in P]
    B=1/(M*c)
    bhat=m.fsum(m.sqrt(z/M) for z in V)**2
    err=m.fsum(abs(x-y) for x,y in zip(H,V))/2
    assert B>=j-1e-10
    if sign==1:
        assert bhat>=j-1e-10
    return [e,M,sign,B,j,err,bhat]
def classical():
    rows=[]
    for e in (0.,.20563593,.6,.88):
        prev=2.
        for M in (4,8,16,32,64,128,256,512,1024,4096,16384):
            a,b=orbit(e,M,1),orbit(e,M,-1)
            rows.extend((a,b))
            assert a[3]<=prev+1e-12
            check(a[3],b[3])
            prev=a[3]
            if e==.6 and M in (4,16,64,256,1024):print('e=.6 M=%4d B=%.10f TV (exact clock, reversed) = %.10f %.10f'%(M,a[3],a[5],b[5]))
        check(a[3],a[4],2e-6);check(a[5],0,3e-6);check(a[6],a[4],2e-6)
        check(b[5],2*m.asin(e)/m.pi,4e-6)
    save("clock-bins.csv",["e","M","sign","B_from_phase","b_over_a","TV_error_of_pair_prediction","B_from_time_and_direction"],rows)
    # Single-visit phase/angle differential versus rate-squared allocation.
    for e in (.05,.20563593,.6,.88):
        j=m.sqrt(1-e*e)
        for k in range(512):
            E=m.tau*(k+.123)/512
            g=1-e*m.cos(E)
            x,y=m.cos(E)-e,j*m.sin(E)
            v=(x*j*m.cos(E)+y*m.sin(E))/(x*x+y*y)
            check(v*g,j)
        # Forward agreement if another clock is declared uniform.
        for M in (3,4,12,20,100):
            s=m.sin(m.pi/M)/(m.pi/M)
            P=[(1-e*s*m.cos(m.tau*k/M+.24))/M for k in range(M)]
            check(M*sum(p*p for p in P),1+(e*s)**2/2)
    print("Ideal clock, comparison clock, reversed assignment, phase and direction checks passed.")
def inverse():
    # Sample ideal equal-time cells. Only their focus-angle increments enter
    # I, the reconstructed phase and the reconstructed relative radius.
    for e in (0.,.20563593,.6,.88):
        j=m.sqrt(1-e*e);M=8192
        E=[anomaly(k/M,e,1) for k in range(M+1)]
        A=[m.atan2(j*m.sin(z),m.cos(z)-e)%m.tau for z in E]
        A[0]=0;A[-1]=m.tau
        density=[M*(r-l)/m.tau for l,r in zip(A,A[1:])]
        I=m.fsum(map(m.sqrt,density))/M
        check(I**2,j,2e-6)
        phase=0.;maxerr=0.;dphase=0.
        for k,g in enumerate(density):
            maxerr=max(maxerr,abs(I/m.sqrt(g)-(1-e*m.cos(anomaly((k+.5)/M,e,1)))))
            phase+=m.tau*m.sqrt(g)/(M*I)
            dphase=max(dphase,abs(phase-E[k+1]))
        assert maxerr<3e-6 and dphase<1e-5,(maxerr,dphase)
        print("Time and angle only. e=%g  area ratio=%.8f  max radius error=%.3g  max phase error=%.3g"%(e,I**2,maxerr,dphase))
    # A synthetic second harmonic has the same integral and no first harmonic.
    e=.6;j=.8;M=1024
    weights=[1-e*m.cos(2*m.tau*k/M) for k in range(M)]
    u=[w/M for w in weights];g=[j/(M*w) for w in weights]
    check(sum(u),1);check(sum(g),1)
    I=sum(m.sqrt(x*y) for x,y in zip(u,g));check(I*I,j)
    wstar=[I*m.sqrt(x/y) for x,y in zip(u,g)]
    check(sum(w*m.cos(m.tau*k/M) for k,w in enumerate(wstar))/M,0)
    check(sum(w*m.sin(m.tau*k/M) for k,w in enumerate(wstar))/M,0)
    check(max(wstar)-min(wstar),2*e)
    print('Second harmonic retains B and fails the one-cosine test.')
def shells():
    getcontext().prec=54
    e=D("0.20563593");a=D("0.38709927")*D(149597870700)
    m0=D("1.32712440041279419e20")/D(299792458)**2
    p=a*(1-e*e); x=m0/p
    print("Mercury nominal m/p",x)
    def z(q,l):
        N=(1-2*x*(1+q)).sqrt();S=(1-(6+2*q)*x).sqrt()
        C=1+l*x*(q-q**3)*S
        return C/(N*S)
    table=[]
    for l in (-1,0,1):
        h,k=z(e,l),z(-e,l)
        contrast=(h-k)/(h+k)
        table.append([l,h,k,contrast,contrast*10**9])
        print("model",l,"near/far contrast in ppb",round(contrast*10**9,7))
    save("mercury-model.csv",["lambda","unnormalized_near","unnormalized_far","contrast","ppb"],table)
    # Independent computation in chi with general N,H and common registered marks.
    for p in (13.,17.,21.):
        for e in (.04,.25,.65):
            j=m.sqrt(1-e*e);x=1/p;d=m.sqrt((1-2*x)**2-4*e*e*x*x)
            for k in range(1000):
                chi=(k+.5)*m.tau/1000;q=e*m.cos(chi);R=p/(1+q)
                N=m.sqrt(1-2/R);S=m.sqrt(1-(6+2*q)*x)
                for H in (1.,1/N,1+.4/R):
                    L=p**1.5
                    phiprime=N*H/S; timeprime=L*d*phiprime/((1+q)*N)**2
                    dEdchi=j/(1+q)
                    val=m.sqrt(timeprime*phiprime)/dEdchi
                    check(val*j/m.sqrt(L*d),H/S)
    ps=[F(13),F(17)];Rs=[F(14),F(18)]
    S2=lambda p,R: 1-4/p-2/R
    A,B,C,D0=[S2(p,R) for p in ps for R in Rs]
    assert B*C-A*D0==(B-A)*(C-A)>0
    print("Two-shell example squared factors",A,B,C,D0,"cross-product gap",B*C-A*D0)
    print("Shell inversion and obstruction checks passed.")
def sample_and_bin():
    # The discrete sample and the two integrated comparisons have different
    # normalizations. Check all three from the same ellipse.
    rows=[]
    for e in (0.,.20563593,.6,.88,.97):
        j=m.sqrt(1-e*e)
        t=e/(1+j)
        right=inv=2.
        for n in (2,4,8,16,32,64,128,256,512,1024):
            point=n/m.fsum(1/(1-e*m.cos(m.tau*i/n)) for i in range(n))
            formula=j*(1-t**n)/(1+t**n)
            check(point,formula)
            assert point<=j+1e-12
            h=[i*m.tau/n for i in range(n+1)]
            time=[(z-e*m.sin(z))/m.tau for z in h]
            phi=[m.atan2(j*m.sin(z),m.cos(z)-e)%m.tau/m.tau for z in h]
            phi[0]=0;phi[-1]=1
            U=[b-a for a,b in zip(time,time[1:])]
            G=[b-a for a,b in zip(phi,phi[1:])]
            bf=n*n/m.fsum(1/u for u in U)
            bi=m.fsum(m.sqrt(u*g) for u,g in zip(U,G))**2
            assert j-1e-12<=bf<=right+1e-12 and j-1e-12<=bi<=inv+1e-12
            right,inv=bf,bi
            rows.append([e,n,point,bf,bi,j])
    save('sample-and-bin.csv',['e','m','point_origin_zero','phase_intervals','time_angle_inverse','j'],rows)
    print('50 comparisons of sampled and integrated phase readings passed.')
    # Exact opening profile. Work on the list of forty reference marks.
    p=[20]*4+[8]*10+[5]*16+[8]*10
    plus=sum((a+b)**2 for a in p for b in p)
    minus=sum((a-b)**2 for a in p for b in p)
    assert F(plus,plus+minus)==F(73,82) and F(minus,plus+minus)==F(9,82)
    assert F(4,5)*F(3**4-1,3**4+1)==F(32,41)
    print('Opening coefficient and paired shares passed.')
def catalogues():
    # Enumerate exact integer roots for positive two-cell clock counts.
    yes=no=0
    for a,b in product(range(1,10),repeat=2):
        for c,d in product(range(10),repeat=2):
            if c+d==0:continue
            X=[a*c,b*d]
            pivot=max(X);roots=[m.isqrt(pivot*x) for x in X]
            if all(r*r==pivot*x for r,x in zip(roots,X)):
                beta,shares=pair(roots,[a,b])
                assert shares==[F(c,c+d),F(d,c+d)]
                assert beta==F(sum(roots)**2,pivot*(a+b)*(c+d))
                yes+=1
            else:no+=1
    print('Integer criterion on',yes+no,'two-cell catalogues.',yes,'admit exact recovery and',no,'fail the square test.')

if __name__=="__main__":
    sample_and_bin()
    catalogues()
    finite()
    classical()
    inverse()
    shells()
