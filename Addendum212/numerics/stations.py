"""MESSENGER 2011-15 reduced ranges. DSN clock tags and geocentric station vectors.

JPL orbital observations: https://ssd.jpl.nasa.gov/dat/planets/messenger.txt
Station coordinates: https://ssd.jpl.nasa.gov/dat/planets/stations_19jul2013.txt
IERS finals2000A.all, Bulletin B values, via skyfield-data.
Use PYTHONPATH=pkg when packages were installed in ./pkg.
"""
import calendar
from pathlib import Path
import erfa
import numpy as np

HERE = Path(__file__).resolve().parent
J0 = 2451545.0
D = 86400.0
ASRAD = np.pi / 648000.0

def _tai_offset(mjd):
    """UTC to TAI offset, only for the 2011 to March 2015 mission interval."""
    mjd = np.asarray(mjd)
    assert np.all((mjd >= 55562) & (mjd < 57204))
    return 34.0 + (mjd >= 56109)  # 2012-07-01

def _earth_orientation(path):
    if path is None:
        path = HERE/'finals2000A.all'
        if not path.exists():
            import skyfield_data
            path = Path(skyfield_data.__file__).parent/'data/finals2000A.all'
    rows = []
    for line in Path(path).read_text().splitlines():
        if not line[7:15].strip():
            continue
        day = float(line[7:15])
        if 55640 <= day <= 57110:
            rows.append([day] + [float(line[a:b]) for a,b in
                         [(134,144), (144,154), (154,165), (165,175), (175,185)]])
    day,xp,yp,ut1utc,dx,dy = np.asarray(rows).T
    assert np.all(np.diff(day)==1)
    dat = _tai_offset(day)
    # Interpolate continuous UT1 minus TAI through 2012-06-30.
    t = day - 51544.5 + dat / D
    return t, [xp*ASRAD, yp*ASRAD, ut1utc-dat, dx*ASRAD/1000, dy*ASRAD/1000]

def _station(tai, xyzv, eop):
    ts, series = eop
    assert np.min(tai) >= ts[0] and np.max(tai) <= ts[-1]
    xp,yp,ut1tai,dx,dy = [np.interp(tai, ts, col) for col in series]
    tt = tai + 32.184 / D
    ut1 = tai + ut1tai / D
    xyz = xyzv[:,:3] + xyzv[:,3:] * (tt[:,None] / 365.25 - 5.)
    x,y,s = erfa.xys06a(J0,tt)
    c2i = erfa.c2ixys(x + dx, y + dy, s)
    rpm = erfa.pom00(xp,yp,erfa.sp00(J0,tt))
    mat = erfa.c2tcio(c2i, erfa.era00(J0,ut1), rpm)
    gcrs = np.einsum('bji,bj->bi',mat,xyz)
    xx,yy,zz = xyz.T
    dtdb = erfa.dtdb(J0, tt, (ut1 + .5)%1, np.arctan2(yy,xx),
                      np.hypot(xx,yy)*1e-3, zz*1e-3)
    tdb = tt + dtdb/D
    return tdb,gcrs,dtdb,mat

def load(obs=None, coords=None, eop=None):
    """Return tags at the DSN, both legs. TDB times are days relative to J2000.

    seconds is the two-way measured duration in TT, elapsed_tdb its TDB
    equivalent. Use these durations directly to avoid loss of precision.
    xyz_tx, xyz_rx are GCRS station positions in m, before local site motion
    (e.g. solid Earth tide) and before barycentric coordinate corrections.
    Also accepts the two original JPL text files as obs and coords.
    """
    data = np.array([line.split() for line in Path(obs or HERE/'messenger.txt').read_text().splitlines()
                     if line.strip() and not line.lstrip().startswith('#')])
    sc,tx,rx,yr,mon,day,time,delay,cable = data.T
    assert np.all(sc == '11') and np.all(tx==rx)
    sta = rx.astype(int)
    cable = cable.astype(float)
    assert np.all(cable == 77*np.isin(sta,[24,25,26]))
    months = {v.upper():i for i,v in enumerate(calendar.month_abbr) if i}
    im = np.array([months[z] for z in mon])
    _,mjd = erfa.cal2jd(yr.astype(int), im, day.astype(int))
    sec = np.array([list(map(float,z.split(':'))) for z in time]) @ [3600.,60.,1.]
    sec -= cable * 1e-6
    seconds = delay.astype(float) * 1e-6
    tai_rx = mjd-51544.5 + (sec + _tai_offset(mjd))/D
    tai_tx = tai_rx - seconds/D
    coords = coords or HERE/'stations.txt'
    table = {}
    for ln in Path(coords).read_text().splitlines():
        c = ln.split()
        if len(c) in (7,9) and c[0].isdigit() and int(c[0]) in sta:
            table[int(c[0])] = list(map(float,c[-6:]))
    xyzv = np.array([table[i] for i in sta])
    assert np.all(np.abs(np.linalg.norm(xyzv[:,:3],axis=1)-6370000.) < 30000.)
    eo = _earth_orientation(eop)
    result = dict(station=sta, seconds=seconds, mjd=mjd, utc_sec=sec)
    for key, epoch in [('tx',tai_tx), ('rx',tai_rx)]:
        tdb,xyz,dtdb,c2t = _station(epoch,xyzv,eo)
        result[key] = tdb
        result['xyz_'+key] = xyz
        result['dtdb_'+key] = dtdb
        result['c2t_'+key] = c2t
    result['elapsed_tdb'] = seconds + (result['dtdb_rx'] - result['dtdb_tx'])
    return result


def solid_tide(kernel,tdb,xyz):
    """Approximate station displacement (m), same axes as xyz (GCRS, m).

    Dominant in-phase degree-2 and degree-3 terms only, per IERS Conventions
    2010 §7.1.1 (7.5, 7.6). Kernel is an open jplephem JPL DE SPK.
    This omits frequency corrections, loading and polar tides.
    """
    norm = lambda a: np.linalg.norm(a,axis=1,keepdims=True)
    pos = lambda i,j: 1000.0*kernel[i,j].compute(J0,tdb).T
    sun = pos(0,10)-pos(0,3)-pos(3,399)
    moon = pos(3,301)-pos(3,399)
    radius = 6378136.6
    u = xyz/norm(xyz)
    p2 = (3*u[:,2:3]**2-1)/2
    h2,l2 = .6078-.0006*p2, .0847+.0002*p2
    h3,l3 = .292, .015
    dxyz = np.zeros_like(xyz)
    for body, mass_ratio in [(sun,332946.0487),(moon,1/81.300569)]:
        direction = body/norm(body)
        c = np.sum(u*direction,axis=1,keepdims=True)
        delta = direction-u*c
        scale = radius/norm(body)
        d2 = h2*(3*c*c-1)*u/2 + 3*l2*c*delta
        d3 = h3*(5*c*c-3)*c*u/2 + 1.5*l3*(5*c*c-1)*delta
        dxyz += mass_ratio*radius*scale**3*(d2+scale*d3)
    return dxyz

if __name__=='__main__':
    r=load()
    print({k:v.shape for k,v in r.items()})
    print({k:v[0] for k,v in r.items() if not k.startswith('c2t_')})
    speed = np.linalg.norm(r['xyz_rx']-r['xyz_tx'],axis=1) / r['seconds']
    print('Surface mean chord speed, m/s:',min(speed),max(speed))
    print('DSN TT to TDB two-way correction in m, one-way equivalent:',
          np.percentile((r['dtdb_rx']-r['dtdb_tx'])*299792458/2,[0,25,50,75,100]))
