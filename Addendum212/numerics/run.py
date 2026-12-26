"""Run the crossing tests with the source tables. See README.md."""
from pathlib import Path
import os,sys,csv,hashlib
import numpy as np
from scipy.integrate import quad
import ranging as rr
from model import *
from fits import phase,base,cv,rms
OUT=HERE/'results'
OUT.mkdir(exist_ok=True)
def write(name,rows):
    with (OUT/name).open('w',newline='') as f:
        z=csv.DictWriter(f,fieldnames=rows[0].keys(),lineterminator='\n')
        z.writeheader()
        z.writerows(rows)
def timing():
    e=e0
    def q(u):return e*np.cos(u)
    def W(u):
        y=1+q(u)
        return np.sqrt(p**3/mu)*np.sqrt((1-2*x)**2-4*e**2*x**2)/(y**2*(1-2*x*y))
    def T(u):return W(u)/np.sqrt(1-(6+2*q(u))*x)
    def dT(u):return x*W(u)*(q(u)-q(u)**3)
    def integrate(f,r):return quad(f,0,r,epsabs=1e-14,epsrel=1e-12)[0]
    o=np.pi/2; ret=2*np.pi
    t0,period=integrate(T,o),integrate(T,ret)
    dt,dper=integrate(dT,o),integrate(dT,ret)
    f=t0/period
    gain=x*e*(1-2*e**2/3)
    print(f'Gain {gain:.14g} rad, {gain*648e6/np.pi:.12f} mas, {gain*p:.6f} m at p')
    print(f'Coordinate time {t0:.9f} s, period {period:.9f} s, fraction {f:.13f}')
    print(f'Unit changes {1000*dt:.9f} ms and {1000*dper:.9f} ms. Two-mark statistic {-2000*(dt-f*dper):.9f} ms')
    assert abs(1000*(dt-f*dper)-6.03121843)<1e-7
    assert abs(gain*648e6/np.pi-1.097467953503)<1e-10
def checksum(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def calc(name):
    g=geometry()
    g.update(compute(g))
    assert len(g['t'])==813 and g['rmin'].min()/p>.79
    print(name,'number, DSN count, minimum ray radius / p',len(g['t']),len(np.unique(g['station'])),round(g['rmin'].min()/p,7))
    deg=np.rad2deg(phase(g))
    out=abs(deg-90)<10
    assert out.sum()==28 and (abs(deg-90)<1).sum()==4
    tags0=['station','mercury','frame']
    stress=['plasma','shap','precess','block']
    variants={'primary':tags0,'all_states':base[:-1], 'solar':tags0+['solar'],
      'all_solar':base,'separate':tags0+['solar','separate'],
      'flexible':tags0+['solar']+stress, 'all_flexible':base+stress,
      'offset_only':['offset','mercury','frame']}
    u,y,s=cv(g,tags0,'mer',out)
    v,y2,h=cv(g,tags0,'joint',out)
    assert np.max(abs(y-y2))<1e-6 and u['rank']==22
    print('Outward test',u['n'],'observations. RMS in m, lambda = 0, +1, -1')
    for info in [u,v]:print(' ',*[f'{info[k]:.5f}' for k in ['r0','r1','rneg']])
    print('First-order scalar fit on training rows',u['b_train'],v['b_train'])
    # Every new fit uses a distinct training mask and an unchanged test set definition.
    rows=[]
    for typ,tags in variants.items():
        for sig in (['mer'] if 'separate' in tags else ['mer','joint']):
            for sign in (1,-1):
                for width in (1,5,10,15,20):
                    test=abs(deg-sign*90)<width
                    z,_,_=cv(g,tags,sig,test)
                    rows.append(dict(ephemeris=name,model=sig,nuisance=typ,branch=('out' if sign==1 else 'in'),half_width_deg=width,**z))
    write(name+'_sensitivity.csv',rows)
    # Drop an extra margin so that the nearest neighbouring observations are not training data.
    gaps=[]
    for window in (10,15,20,25,30):
        gap=abs(deg-90)<window
        for sig in ['mer','joint']:
            f,y1,s1=cv(g,tags0,sig,gap)
            gaps.append(dict(ephemeris=name,model=sig,excluded_width_each_side=window,
                    n_train=int((~gap).sum()),n_test=int(out.sum()),r0=rms(y1[out]),
                    r1=rms((y1-s1)[out]),rneg=rms((y1+s1)[out])))
    write(name+'_guards.csv',gaps)
    raw=np.loadtxt(HERE/'messenger.txt',dtype=str)
    assert len(raw)==len(deg)
    obs=[]
    for i in range(len(deg)):
        obs.append(dict(row=i+1,station=int(g['station'][i]),UTC_tag=' '.join(raw[i,3:7]),
            tdb_bounce_days_j2000=g['t'][i],phase_deg=deg[i],test=int(out[i]),
            minimum_ray_radius_over_p=g['rmin'][i]/p,raw_oc_m=g['oc'][i],
            zero_m=y[i],mer_plus_m=y[i]-s[i],mer_minus_m=y[i]+s[i],joint_plus_m=y[i]-h[i],
            joint_minus_m=y[i]+h[i],mer_response_m=s[i],joint_response_m=h[i]))
    write(name+'_predictions.csv',obs)
    write(name+'_outward.csv',[r for r in obs if r['test']])
    print('Nearest outward row:',obs[np.argmin(abs(deg-90))])
    if name=='DE421':
        assert abs(u['r0']-.80155)<.002 and abs(u['r1']-12.6871)<.01
        # Numerical convergence and sign checks, not statistical confidence tests.
        a2=ray(g['A'],g['P'],96)[0]; b2=ray(g['B'],g['P'],96)[0]
        err=max(abs(.5*(a2+b2*g['w'])-g['path']))
        print('48 vs 96 ray nodes, max absolute difference (m)',err)
        assert err<1e-7
        g2=dict(g,**compute(g,step=.125))
        h2=cv(g2,tags0,'mer',out)
        print('Half orbit interpolation step, changes in r0,r1 (m)',h2[0]['r0']-u['r0'],h2[0]['r1']-u['r1'])
        assert max(abs(h2[0][k]-u[k]) for k in ('r0','r1','rneg'))<.001
        for sig in ['mer','joint']:
            for amp in [-1.,.2,1.]:
                obs2=dict(g,oc=g['oc']+amp*g[sig])
                f2=cv(obs2,tags0,sig,out)[0]
                assert abs(f2['b_train']-cv(g,tags0,sig,out)[0]['b_train']-amp)<1e-7
        print('Linear injection and recovery checks passed.')
if __name__=='__main__':
    assert __debug__
    for path in [HERE/'messenger.txt',HERE/'stations.txt',de421file,de421file.with_name('finals2000A.all')]:
        print(path.name,checksum(path))
    timing()
    calc('DE421')
    if len(sys.argv)>1:
        q=Path(sys.argv[1])
        print(q.name,checksum(q))
        rr.K=SPK.open(str(q))
        calc('DE440')
