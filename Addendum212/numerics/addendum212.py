"""Reproduce the analytic and passage comparisons of Addendum 212.

Run with standard Python 3.12 and mpmath 1.3.0 from this directory.
No network, raw ephemeris or re-estimation required for this stage.
"""
import csv
from math import sqrt
from pathlib import Path
import mpmath as mp
mp.mp.dps = 50
mpf = mp.mpf
path = Path(__file__).resolve().parent
out = path / 'results'
mu = mpf('1.32712440041279419e20')
e = mpf('0.20563593')
p = mpf('0.38709927')*149597870700*(1-e**2)
x = mu/(299792458**2*p)
L = mp.sqrt(p**3/mu)
d = mp.sqrt((1-2*x)**2-4*e**2*x**2)
a = mp.pi/2
def w(q):
    return L*d/((1+q)**2*(1-2*x*(1+q)))
def clock(r):
    q=e*mp.cos(r)
    return w(q)/mp.sqrt(1-(6+2*q)*x)
def shift(r):
    q=e*mp.cos(r)
    return x*w(q)*(q-q**3)
def check_clock():
    halves=[0,a,2*a,3*a,4*a]
    u0,T0=mp.quad(clock,[0,a]),mp.quad(clock,halves)
    A,B=mp.quad(shift,[0,a]),mp.quad(shift,halves)
    # 2*x*w(q)*P(q)/(L*d) = 1-4*x/(1+q)-k/(1-2*x-2*x*q).
    # Integrate 1/(a+b cos(t)) on the first quarter and a full cycle.
    k=(1-2*x)*(1-4*x)
    s=mp.sqrt(1-e**2)
    Ac=L/2*(d*(a-4*x*mp.acos(e)/s)-k*mp.acos(-2*x*e/(1-2*x)))
    Bc=mp.pi*L*(d*(1-4*x/s)-k)
    assert 0<A and B<0 and abs(A-Ac)<mpf('1e-40') and abs(B-Bc)<mpf('1e-40')
    g=x*e*(1-2*e**2/3)
    u=mp.sqrt(1-6*x)
    assert 0 < A/w(0) < g
    for key,val in [('elapsed (s)',u0),('radial period (s)',T0),('F0',u0/T0),
        ('A (ms)',1000*A),('B (ms)',1000*B),('two marks (ms)',2000*(u0/T0*B-A)),
        ('shell angle (mas)',g*648000000/mp.pi),('shell arc (m)',p*g),
        ('fixed-time tangent (m)',p*(g-A/w(0))),('fixed-time radial (m)',-p*e*A*u/w(0)),
        ('fixed-time angle at reference aphelion (mas)',-B*324000000/(w(-e)*mp.pi))]:
        print(key,mp.nstr(val,18))
def score(group,model):
    y=[float(v['zero_m']) for v in group]
    t=[float(v[model+'_response_m']) for v in group]
    assert all(abs(y0-k*s-float(row[model+col]))<1e-9
               for row,y0,s in zip(group,y,t) for k,col in [(1,'_plus_m'),(-1,'_minus_m')])
    def E(k):
        return sqrt(sum((z-k*s)**2 for z,s in zip(y,t))/len(t))
    z=sum(s*s for s in t)
    G=sqrt(z/len(t))
    b=sum(i*j for i,j in zip(y,t))/z
    for k in [-1,0,1,.02,.13]:
        assert abs(E(k)**2-E(0)**2-G**2*((k-b)**2-b**2))<1e-8
    return dict(n=len(t),zero=E(0),plus=E(1),minus=E(-1),G=G,b=b,lo=max(-1,min(0.,2*b)),
                hi=min(1,max(0.,2*b)),trial_002=E(.02),
                zero_wins=sum(abs(v)<min(abs(v-u),abs(v+u)) for v,u in zip(y,t)))
def check_groups(ephem,model):
    with (out/(ephem+'_predictions.csv')).open() as f:
        rows=list(csv.DictReader(f))
    assert len(rows)==813
    keep=[r for r in rows if 80<float(r['phase_deg'])<100]
    assert len(keep)==28 and all(r['test']=='1' for r in keep)
    groups={}
    last=None
    for r in keep:
        t=float(r['tdb_bounce_days_j2000'])
        if last is None or t-last>10:
            label=r['UTC_tag'][:8]
            assert label not in groups
            groups[label]=[]
        groups[label].append(r)
        last=t
    assert len(groups)==7
    result=[dict(ephemeris=ephem,model=model,passage=label,**score(group,model))
            for label,group in groups.items()]
    total=score(keep,model)
    W=lambda r:r['n']*r['G']**2
    assert abs(sum(W(r)*r['b'] for r in result)/sum(map(W,result))-total['b'])<1e-12
    assert all(r['zero']<min(r['plus'],r['minus']) for r in result)
    assert min(r['b'] for r in result)<0<max(r['b'] for r in result)
    if ephem=='DE421' and model=='mer':
        labels=[-1.,0.,1.,.02]
        assert total['zero_wins']==24
        assert [k for k in labels if all(r['lo']<=k<=r['hi'] for r in result)]==[0.]
        assert [k for k in labels if total['lo']<=k<=total['hi']]==[0.,.02]
    result.append(dict(ephemeris=ephem,model=model,passage='Pooled',**total))
    print(ephem,model,'group wins 7/7, pooled',total)
    return result
if __name__=='__main__':
    check_clock()
    rows=[r for ephem in ('DE421','DE440') for model in ('mer','joint')
          for r in check_groups(ephem,model)]
    with (out/'passages212.csv').open('w',newline='') as f:
        wri=csv.DictWriter(f,fieldnames=rows[0].keys())
        wri.writeheader()
        wri.writerows(rows)
    print('All checks passed.')
