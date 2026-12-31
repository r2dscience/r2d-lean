"""Independent arithmetic and figure checks for Geometry Before Observation."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import atan2, comb, cos, pi, exp
from pathlib import Path
import re, struct, xml.etree.ElementTree as ET

assert __debug__, "Use an interpreter with assertions enabled."
root = Path(__file__).resolve().parents[1]
article = (root / 'addenda/addendum-263-geometry-before-observation.md').read_text(encoding="utf8")
figures = [root / 'addenda' / f for f in re.findall(r'\]\((figures/[^)]+\.png)\)', article)]
assert len(figures) == len(set(figures)) == 6
for f in figures:
    raw = f.read_bytes()
    assert raw.startswith(b"\x89PNG\r\n\x1a\n")
    assert struct.unpack('>II',raw[16:24]) == (3200,4000)
    svg = ET.parse(f.with_suffix('.svg'))
    assert svg.getroot().get('viewBox') == '0 0 1280 1600'
print("6 illustrated sections, 6 print PNG files, 6 matching SVG masters")

rows = [''.join(r) for r in product('01',repeat=4)]
w = Counter(r.count('1') for r in rows)
assert [w[k] for k in range(5)] == [1,4,6,4,1]
assert F(len(rows)**2,2*w[2]**2)==F(32,9)
free = Counter((a.count('1'),b.count('1')) for a,b in product(rows,repeat=2))
copy = Counter((a.count('1'),a.count('1')) for a in rows)
assert (sum(free.values()),sum(copy.values()),free[2,2],copy[2,2])==(256,16,36,6)
for i in range(5):
    for k in range(2):
        assert sum(n for z,n in free.items() if z[k]==i) == 16*copy[i,i]
print("1 and 2: 1 4 6 4 1, squared area 32/9, joint centers 36 and 6")

# Full signed grids, using binomial coefficients instead of the Lean recurrence.
for m,n in [(2,9),(32,101),(128,405)]:
    W={k:comb(2*m,k+m) for k in range(-m,m+1)}
    def grid(t):
        return {(k,j) for k in W for j in W if t*W[k]*W[j] >= 100*W[0]**2}
    g=grid(271)
    assert g==grid(272) and len(g)==n
    if m==32: middle=g
print("3A: both exact endpoint tests agree on every pair. Counts 9, 101, 405.")
edge={(x,y) for x,y in middle if any(z not in middle for z in
    [(x+1,y),(x-1,y),(x,y+1),(x,y-1)])}
lap=sorted(edge,key=lambda z:atan2(z[1],z[0])%(2*pi))
assert len(lap)==32 and [x*x+y*y for x,y in lap]==[25,26,29,25,32,25,29,26]*4
print("4: 32 distinct boundary sites, four identical distance profiles")

six={x for x in rows if x.count('1')==2}
def left(x): return x[:2].count('1')
def following(x):
    for i,j in product([0,1],[2,3]):
        r=list(x)
        r[i],r[j]=r[j],r[i]
        yield ''.join(r)
def counts(xs): return [sum(left(x)==k for x in xs) for k in (0,1,2)]
T={}
assert counts(six)==[1,4,1]
for x in six:
    nxt=list(following(x))
    assert set(nxt)<=six
    row=[F(n,4) for n in counts(nxt)]
    assert T.setdefault(left(x),row)==row
    if left(x)==1:
        pairs=[(y,z) for y in nxt for z in following(y)]
        assert len(pairs)==16
        assert sum(left(z)==1 for y,z in pairs)==12
        assert sum(left(y)==left(z)==1 for y,z in pairs)==4
assert T[1]==[F(1,4),F(1,2),F(1,4)] and T[0]==T[2]==[0,1,0]
w=counts(six)
assert [sum(w[i]*T[i][j] for i in T) for j in range(3)]==w
records=[g.get('data-row') for g in svg.iter() if 'data-row' in g.attrib]
assert len(records)==11 and set(records[:6])==six
assert records[6]==records[7] and records[7:]==['1010','0011','0110','1100']
assert all(y in set(following(x)) for x,y in zip(records[7:],records[8:]))
print("3B and 5: pictured sequence 1 0 1 2, stationary 4/6, returns 1/2 and 3/4, stay 1/4")
marks=[g for g in svg.iter() if g.get('id','').startswith('detector')]
assert [len(g) for g in marks]==[1,1024]
for g in marks:
    assert [e for e in g if e.get('fill')=='#FFA664']==[g[-1]]
    assert abs(float(g[-1].get('cx'))-(942+.32*252))<1e-8
curve=next(g for g in svg.iter() if g.get('id')=='expected')
points=[tuple(map(float,p.split())) for p in curve[-1].get('d')[1:].split('L')]
assert len(points)==601
for j,(xp,yp) in enumerate(points):
    x=j/300-1
    w=(.51+.49*cos(6*pi*x))*exp(-1.37*x*x)
    assert abs(xp-942-252*x)<.00051 and abs(yp-737+200*w)<.00051
print("5: expected relative profile at 601 coordinates and the 1 + 1024 simulated screens")
