"""Numerical and finite checks for 'When the Moon Returns'. Standard Python 3."""
from fractions import Fraction as F
from itertools import product
from math import sqrt, isclose

# Daher et al. (2021), Table 6, https://doi.org/10.1029/2021JE006875
# da in mm/yr, de in 10^-12/yr, Earth angular acceleration in arcsec/century^2.
data = {name: tuple(map(F, row)) for name, row in (
    ("M2", ("31.3", "-1.11", "-930")),
    ("N2", ("2.23", "17.4", "-44.2")),
    ("O1", ("4.98", "-0.176", "-73.8")),
    ("Q1", ("0.283", "2.20", "-2.80")),
)}
def slopes(name):
    da, de, spin = data[name]
    return de / da, spin / da

def area_from_rates(R):
    assert R != 1
    return 1 - F(1, 3) / (1 - R)

def form_from_table(base, side):
    m, n = slopes(base)[0], slopes(side)[0]
    R = n / m
    beta = area_from_rates(R)
    small = (1-beta)/2
    assert 6 * small * (1-R) == 1
    assert (beta - F(2,3)) / (beta-1) == R
    # Clear denominators as in recover_scaled_area in R2D218/Area.lean.
    v, u = n-m, n-F(2,3)*m
    assert u / v == beta and 3*(v-u) == -m
    print(f"{side}/{base}: R = {float(R):.6f}, beta = {float(beta):.9f}, "
          f"e = {sqrt(1-float(beta**2)):.7f}, smaller share = {float(small):.9f}")
    assert abs(float(beta)-beta0)<1e-6

# NASA Eclipse Web Site, mean eccentricity and anomalistic month.
# Williams, Boggs & Ratcliff (2016), LPSC 1096, fitted mean secular trend.
e0, period, de0 = 0.0549, 27.55455, 1.50e-11
beta0 = sqrt(1-e0**2)
db = -e0*de0/beta0
print(f"Mean Kepler proxy: beta = {beta0:.9f}, smaller share = {(1-beta0)/2:.9f}")
print(f"Rate of beta = {db:.6g}/yr, smaller share = {-db/2:.6g}/yr")
print(f"Per mean anomalistic interval (average only): {db*period/365.25:.6g}")
print(f"Ratio predicted using e = 0.0549: {(beta0-2/3)/(beta0-1):.6f}")
form_from_table("M2","N2")
form_from_table("O1","Q1")
for semi, di in (("M2","O1"),("N2","Q1")):
    spin_ratio = slopes(semi)[1] / slopes(di)[1]
    print(f"Spin braking per unit recession, {semi}/{di}: {float(spin_ratio):.5f}")
    assert abs(float(spin_ratio)-2)<.01

# Envelopes if each table entry was rounded by half its displayed last digit.
# These are bounds for decimal rounding only, not statistical confidence limits.
def endpoints(s):
    p = len(s.split(".")[1])
    h = F(1, 2*10**p)
    return F(s)-h, F(s)+h
for vals in (("31.3","-1.11","2.23","17.4"),("4.98","-0.176","0.283","2.20")):
    es = [sqrt(1-float(area_from_rates((dn/an)/(dm/am))**2))
          for am,dm,an,dn in product(*(endpoints(s) for s in vals))]
    assert min(es)<e0<max(es)
    print(f"Rounding envelope for e: {min(es):.7f} to {max(es):.7f}")

# Check area against clock-weighted phase marks of a single frozen ellipse.
# Uniform midpoint quadrature in eccentric anomaly. du = (1-e cos E) dp.
from math import cos, pi
for e in [0., e0, .6, .95]:
    M = 2048
    w = [1-e*cos(2*pi*(i+.5)/M) for i in range(M)]
    beta = M / sum(1/wi for wi in w)
    scatter = sum((1-wi)**2/wi for wi in w)/M
    assert isclose(beta, sqrt(1-e*e), abs_tol=1e-12)
    assert isclose(1/beta-1, scatter, abs_tol=1e-12)
print("Clock vs area comparison verified at four eccentricities.")

def totals(t):
    u,v,w,z = t
    return 2*(u+v+w+z), v+z, -2*(u+v)-w-z
seen = {}
for t in product(range(9), repeat=4):
    key = totals(t)
    s = seen.setdefault(key,t)
    k = t[0]-s[0]
    assert tuple(a-b for a,b in zip(t,s)) == (k,-k,-k,k)
    assert t == s or all(a != b for a,b in zip(t,s))
assert totals((1,0,0,1)) == totals((0,1,1,0)) == (4,1,-3)
for x in range(5):
    assert totals((x,4-x,4-x,x)) == (16,4,-12)
print(f"Checked {9**4} bounded four-weight records in {len(seen)} classes.")
from pathlib import Path
import csv
out=Path(__file__).resolve().parent/'verification'
out.mkdir(exist_ok=True)

def save(name,rows):
    with (out/name).open("w",newline="",encoding="utf-8") as stream:
        csv.writer(stream,lineterminator="\n").writerows(rows)

def exact(x):
    return str(F(x))

samples=[]
for h,d,num,den in [(10,6,32,41),(20,12,32,41),(20,13,462,631),(20,11,558,679)]:
    ks=(h-d,h,h+d,h)
    val=1/sum(F(sum(ks),16*k) for k in ks)
    assert val==F(num,den)==F(2*(h*h-d*d),2*h*h-d*d)
    samples.append([*ks,exact(val)])
save('samples.csv',[['first','second','third','fourth','beta4']]+samples)

ratios=[]
for base,side in (('M2','N2'),('O1','Q1')):
    m,n=slopes(base)[0],slopes(side)[0]
    R=n/m
    beta=area_from_rates(R)
    ratios.append([base,side,exact(R),exact(beta),exact((1-beta)/2),
                   f"{float(R):.2f}",f"{float(beta):.5f}",f"{sqrt(1-float(beta**2)):.4f}"])
save('slopes.csv',[['first','second','R','beta','s_minus','rounded R','rounded beta','rounded e']]+ratios)
assert ratios[0][3]=='5462702/5470953' and ratios[1][3]=='187316/187599'
assert F('30.4')+F('46.2')==2*F('38.30')
assert round(float(F('7.9')-F('0.0549')*F('38.30')),1)==5.8
assert (F('29.5')-F('28.53')) == F('30.5')-F('29.53') == F('.97')
# Analytical test of the readout under independent changes of units.
for beta in (F(4,5),F(2,3),F(662,663),F(1,2)):
    for K in (F(3),F(-7,9)):
        D0=K*(beta-1)
        D1=K*(beta-F(2,3))
        assert area_from_rates(D1/D0)==beta

# Treat only printed recession decimals as exact input weights.
# Integers below count 1/3000 mm per Julian year.
orders=(2,2,1,1)
j=(2,3,2,3)
row=tuple(3000*data[s][0]/ji for s,ji in zip(data,j))
assert row==(46950,2230,7470,283)
u,v,w,z=row
def exchanged(k):
    return (u+k,v-k,w-k,z+k)
assert exchanged(1500)==(48450,730,5970,1783)
assert totals(row)==(113866,2513,-106113)
lo,hi=-int(min(u,z)),int(min(v,w))
assert (lo,hi)==(-283,2230)
assert min(exchanged(lo-1))<0 and min(exchanged(hi+1))<0
# Exact rational states to check the algebra. These choices are not estimates.
beta,K,H,f,g=F(662,663),F(7,5),F(13,3),F(25,7),F(4,9)
def rates(t):
    A=sum(ji*ti for ji,ti in zip(j,t))
    E=sum(K*(ji*beta-2)*ti for ji,ti in zip(j,t))
    B=-sum(H*mi*ti for mi,ti in zip(orders,t))
    powers=[(mi*f-ji*g)*ti for mi,ji,ti in zip(orders,j,t)]
    x,y,z0=totals(t)
    assert (A,E,B,sum(powers))==(x+y,K*(beta*(x+y)-x),H*z0,-f*z0-g*A)
    return (A,E,B,sum(powers)),sum(powers[:2]),sum(powers[2:])
base,p2,p1=rates(row)
for k in range(lo,hi+1):
    t=exchanged(k)
    assert min(t)>=0 and totals(t)==totals(row)
    same,s2,s1=rates(t)
    assert same==base and s2-p2==k*g and s1-p1==-k*g
print(f"All {hi-lo+1} scaled integer assignments checked. Total power invariant, subtotals identified.")
# Nominal scale in SI, using JPL's tabulated GM values (km^3/s^2) and G.
force=F('398600.435507e9')*F('4902.800118e9')/(2*F('6.67430e-11')*(384400000**2))
def power_gw(k):
    return force*F(k,3000)*F(1,1000)*F(1,31557600)*F(1,10**9)
assert round(float(power_gw(1500)),2)==1.57
print(f"Semi-diurnal subtotal change at k=0.5 mm/yr: {float(power_gw(1500)):.7f} GW.")
table=[['shift units','M2 mm/yr','N2 mm/yr','O1 mm/yr','Q1 mm/yr','sum mm/yr','X','Y','Z','semi change GW','diurnal change GW']]
for k in [0,1500]:
    t=exchanged(k)
    da=[ti*ji/3000 for ti,ji in zip(t,j)]
    assert sum(da)==F('38.793')
    table.append([k,*[f"{float(x):.3f}" for x in da+[sum(da)]],*totals(t),f"{float(power_gw(k)):.7f}",f"{float(-power_gw(k)):.7f}"])
save('exchange.csv',table)
print('PASS. Samples, slope pairs, nominal rates and power comparison verified.')
