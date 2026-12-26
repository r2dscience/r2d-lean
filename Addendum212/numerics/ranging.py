"""Reconstruct DSN two-way range closure at the reported transmit/receive epochs."""
from pathlib import Path
import numpy as np
from jplephem.spk import SPK
import stations
HERE=Path(__file__).resolve().parent
import skyfield_data
de421file=Path(skyfield_data.__file__).parent/'data'/'de421.bsp'
K=SPK.open(str(de421file))
c=299792458.
mu=1.32712440041279419e20
AU=149597870700.
D=86400.
a0=.38709927*AU
e0=.20563593
p=a0*(1-e0**2)
m=mu/c**2
x=m/p
def dot(a,b):return np.sum(a*b,axis=-1)
def norm(a):return np.sqrt(dot(a,a))
def mul(a,b):return np.asarray(a)[...,None]*b
def unit(a):return a/norm(a)[...,None]
def sp(k,t,vel=False):
    i=3 if k in (399,301) else 0
    z=K[i,k]
    if vel:
        y,v=z.compute_and_differentiate(2451545.,t)
        return y.T*1e3,v.T*(1e3/D)
    return z.compute(2451545.,t).T*1e3
def earth(t):
    b,u=sp(3,t,True)
    d,v=sp(399,t,True)
    return b+d,u+v
def site(t,r,tide=True):
    pos,vel=earth(t)
    sun=sp(10,t)-pos
    if tide:
        r=r+stations.solid_tide(K,t,r)
    return pos+mul(1-1.48082686741e-8-m/norm(sun),r)-mul(.5*dot(vel,r)/c**2,vel)
def shapiro(P,Q,t0,t1,allterms=True):
    R=norm(P-Q)
    rr=norm(P-sp(10,t0))+norm(Q-sp(10,t1))
    out=2*m*np.log((rr+R+2*m)/(rr-R+2*m))
    if allterms:
        for k,gm in [(5,1.267e17),(6,3.794e16),(7,5.795e15),(8,6.836e15),(2,3.24859e14),(4,4.2828e13),(399,3.986e14),(301,4.90e12)]:
            if k==399: a,b=P-earth(t0)[0],Q-earth(t1)[0]
            elif k==301: a,b=P-sp(3,t0)-sp(k,t0),Q-sp(3,t1)-sp(k,t1)
            else: a,b=P-sp(k,t0),Q-sp(k,t1)
            L=norm(a-b)
            rr=norm(a)+norm(b)
            out+=2*gm/c**2*np.log((rr+L)/(rr-L))
    return out
def geometry(tide=True,allterms=True):
    d=stations.load()
    ta,tb=d['tx'],d['rx']
    A=site(ta,d['xyz_tx'],tide)
    B=site(tb,d['xyz_rx'],tide)
    t=(ta+tb)*.5
    for i in range(4):
        P=sp(1,t)
        t=tb-(norm(B-P)+shapiro(B,P,tb,t,False))/(c*D)
    P,V=sp(1,t,True)
    UA=unit(P-A)
    UB=unit(P-B)
    sA=shapiro(A,P,ta,t,allterms)
    sB=shapiro(B,P,tb,t,allterms)
    oc=(d['elapsed_tdb']*c-norm(A-P)-norm(B-P)-sA-sB)/2
    sun,Vsun=sp(10,t,True)
    MP=P-sun
    AP=A-sp(10,ta)
    BP=B-sp(10,tb)
    # Sensitivity at fixed reception, including change of bounce time.
    k=(c-dot(UA,V))/(c+dot(UB,V))
    u=(UA+mul(k,UB))*.5
    cosang=dot(unit(MP),unit((AP+BP)/2))
    zen=np.arccos(np.clip(cosang,-1,1))*180/np.pi
    return dict(d,ta=ta,tb=tb,t=t,P=MP,V=V-Vsun,A=AP,B=BP,ua=UA,ub=UB,w=k,u=u,angle=zen,oc=oc,shap=(sA+sB)*.5)
