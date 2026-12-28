"""Independent checks of Addendum 219. Python 3 standard library only."""
from fractions import Fraction as R
from itertools import product
from math import acos, asin, comb, cos, degrees, isclose, radians, sin, sqrt
from pathlib import Path
import csv

OUT = Path(__file__).resolve().parent / "verification"


def table(name, fields, rows):
    with (OUT / name).open('w', encoding='utf8', newline='') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(fields.split())
        writer.writerows(rows)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def test_bound(rows):
    n = len(rows)
    whole = tuple(map(sum, zip(*rows)))
    t = dot(whole, whole)
    q = [dot(v, v) for v in rows]
    b = [dot(v, whole) for v in rows]
    assert sum(b) == t
    assert all(0 < x <= y and y*y <= x*t for x, y in zip(q, b))
    gap = max(n*y*y-x*t for x,y in zip(q,b))
    assert gap >= 0
    separate = all(dot(u,v) == 0 for k,u in enumerate(rows) for v in rows[:k])
    assert (gap == 0) == (separate and len(set(q)) == 1)
    return gap == 0


def general():
    profiles = [p for p in product(range(3), repeat=3) if any(p)]
    hits = sum(test_bound(vs) for vs in product(profiles, repeat=3))
    assert (len(profiles)**3,hits) == (17576,12)
    for n in range(1,17):
        assert test_bound([tuple(int(i == j) for i in range(n)) for j in range(n)])
    assert [round(degrees(acos(sqrt(1/n))),4) for n in range(2,6)] == [
        45, 54.7356, 60, 63.4349]
    print("All 17,576 ordered triples of active three-label profiles with counts 0–2 checked.")
    print("Equality in 12 cases. Distinct-label constructions checked for n = 1 through 16.")


def cyclic():
    data = []
    examples = {}
    for a in range(13):
        for b in range(13-a):
            c = 12-a-b
            v, w, z = (a,b,c), (c,a,b), (b,c,a)
            s = tuple(map(sum,zip(v,w,z)))
            q, cross = dot(v,v), dot(v,w)
            assert s == (12,12,12) and dot(s,s) == 432
            assert all(dot(p,s) == 144 for p in (v,w,z))
            assert dot(v,z) == dot(w,z) == cross
            assert q+2*cross == 144 and 0 <= cross <= q
            beta = R(dot(v,s)**2,q*dot(s,s))
            assert (3*beta-1)/2 == R(cross,q)
            theta = acos(sqrt(float(beta)))
            assert abs(cos(theta)**2+sin(theta)**2*cos(radians(120))-cross/q) < 1e-12
            assert test_bound([v,w,z]) == (cross == 0)
            examples[v] = (q,cross,round(degrees(theta),4))
            data.append((a,b,c,12,q,cross,beta,R(cross,q),f"{degrees(theta):.4f}"))
    assert len(data) == 91
    assert examples[12,0,0] == (144,0,54.7356)
    assert examples[8,4,0] == (80,32,39.2315)
    assert examples[4,4,4] == (48,48,0)
    table("cyclic.csv","a b c K Q C beta3 C_over_Q theta_deg",data)
    print("All 91 cyclic profiles of total 12 and the three manuscript examples checked.")


def contrast():
    data = []
    for values in [(1,1,1),(2,0,1)]:
        p = [R(k,sum(values)) for k in values]
        d = [1-3*x for x in p]
        ms = sum(x*x for x in d)/3
        assert sum(d) == d[2] == 0
        assert ms == 3*dot(p,p)-1 == 3*sum((x-R(1,3))**2 for x in p)
        data.append((*p,*d,ms))
    assert [row[-1] for row in data] == [0,R(2,3)]
    assert dot((2,2,-1),(-1,2,2)) == 0
    like, unlike = comb(5,2)+comb(1,2), 5*1
    assert (like, unlike) == (10,5) and 6*(like-unlike) == 6*5
    assert 3*2**2 == 3*(3+1)
    table("contrast.csv","p1 p2 p3 D1 D2 D3 mean_square",data)
    print("Directional contrasts, signed cancellation and six-peer count checked.")


def tides():
    e, i = 0.0549, 0.0898
    dr = (0.0021+0.0098)/(0.0024+0.0066)
    beta = sqrt(1-e*e)
    af = 3*(1+cos(i))**2/8 * (1-5*e**2/2+13*e**4/16)
    am = 2*(1-1.5*sin(i)**2) * (1.5*e+27*e**3/16)
    data = []
    for name,h in [("Matched rates",2/3),("Inward pair",beta),("Monthly zero",1.0)]:
        u = 1/(1.5+af/am*sqrt(2*dr*(1-h)/h))
        f, m = 2*dr*af**2*u**2, am**2*(1-1.5*u)**2
        x = f/(f+m)
        assert isclose(x,h,abs_tol=1e-13,rel_tol=0)
        inward = ((1-beta)*f-beta*m)/(f+m)
        matched = inward+beta-2/3
        assert abs(inward-(x-beta)) < 1e-13 and abs(matched-(x-2/3)) < 1e-13
        if h == 1:
            assert m == 0 and f > 0 and inward > 0 and matched > 0
        angle = degrees(asin(sqrt(u)))
        data.append((name,*(f"{y:.10f}" for y in (h,u,f,m,x,inward,matched)),f"{angle:.6f}"))
    vals = [round(float(r[-1]),2) for r in data]
    assert vals == [16.82,43.98,54.74]
    table("tides.csv","condition h sin2_epsilon Pf_scaled Pm_scaled x inward_over_Ke_q matched_over_Ke_q obliquity_deg",data)
    print("First crossings in degrees, conditional on the stated calibration:", *vals)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    OUT.mkdir(exist_ok=True)
    general()
    cyclic()
    contrast()
    tides()

