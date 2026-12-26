"""Additional internal checks. Run after run.py. No fitted result is hardwired here."""
import csv
from scipy.integrate import solve_ivp
from model import *
from fits import cv,phase,rms
def isolated():
    # Kepler reference for an independent check of the leading response to h.
    # Start exactly at perihelion, at identical position and velocity.
    e=e0; b=np.sqrt(1-e**2)
    z=np.linspace(0,4*np.pi,2401)
    E=np.unwrap(np.arctan2(b*np.sin(z),e+np.cos(z)))
    n=np.sqrt(mu/a0**3)
    times=(E-e*np.sin(E))/n
    def solve(t,U):
        # Position/velocity in SI units and response to parameter. Newtonian Hessian.
        y,v,d,w=U.reshape(4,3)
        r=norm(y)
        return np.r_[v,-mu*y/r**3,w,-mu/r**3*(d-3*y*dot(y,d)/r**2)+accel(y,v)]
    state=[p/(1+e),0,0,0,(1+e)*np.sqrt(mu/p),0,0,0,0,0,0,0]
    sol=solve_ivp(solve,(0,times[-1]),state,method='DOP853',t_eval=times,rtol=1e-12,atol=1e-12,max_step=D/4)
    assert sol.success
    cs,sn=np.cos(z),np.sin(z)
    I=2*z-e*sn-2*E/b
    J=e*(1-e**2)*sn+e**3*sn**3/3
    radial=-m*e*sn*I
    transverse=m*(J/(1+e*cs)-(1+e*cs)*I)
    expect=np.vstack([radial*cs-transverse*sn,radial*sn+transverse*cs])
    mismatch=np.max(abs(sol.y[6:8]-expect))
    assert mismatch<1e-4
    print('Isolated two-revolution Cartesian vs closed form, max component discrepancy (metres)',mismatch)
def direct():
    g=geometry();g.update(compute(g))
    mask=np.abs(np.rad2deg(phase(g))-90)<10
    t=g['t'][mask]; groups=np.cumsum(np.r_[True,np.diff(t)>10])
    X=g['jac']
    direction,velocity=helio(3,np.array([.5*(min(g['ta'])+max(g['tb']))]))
    a=unit(direction)[0]; b=np.cross(unit(np.cross(direction,velocity))[0],a)
    D0=np.column_stack([g['station']==i for i in sorted(set(g['station']))])
    design=np.column_stack([D0,X[:,[0,1,2,6,7,8]],X[:,3:6]@a,X[:,9:12]@a,X[:,9:12]@b])
    # Compare an independent QR solution for each fixed parameter to the released predictions.
    Q,R=np.linalg.qr(design[~mask])
    assert np.linalg.matrix_rank(R)==22
    with (HERE/'results'/'DE421_outward.csv').open() as f:
        data=list(csv.DictReader(f))
    for signal_name in ('mer','joint'):
        for k,col in [(0,'zero_m'),(1,signal_name+'_plus_m'),(-1,signal_name+'_minus_m')]:
            response=g['oc']-k*g[signal_name]
            beta=np.linalg.solve(R,Q.T@response[~mask])
            resid=response[mask]-design[mask]@beta
            mismatch=np.max(abs(resid-np.array([float(r[col]) for r in data])))
            print('Independent QR vs SVD,',signal_name,k,'maximum discrepancy (m)',mismatch)
            assert mismatch<1e-5
            if k==0:zero=resid.copy()
            else:
                wins=sum(rms(zero[groups==i])<rms(resid[groups==i]) for i in np.unique(groups))
                print('Passages favoring reciprocity',wins,'of',int(groups.max()))
    # Derivative of radial shift f: f' - f/r = h. Integrating the total
    # derivative is an independent way to compute the light-path response.
    for j in ['A','B']:
        A,P=g[j],g['P']; n=unit(A-P); L=norm(A-P)
        f=lambda R:m*(2-1.5*p/R+(p/R)**2/3)
        t,w=np.polynomial.legendre.leggauss(64)
        r=norm(P[:,None,:]+(1+t[None,:,None])*.5*(A-P)[:,None,:])
        result=f(norm(A))*dot(unit(A),n)-f(norm(P))*dot(unit(P),n)-.5*L*((f(r)/r)@w)
        err=max(abs(result-ray(A,P)[0]))
        print('Light path integration-by-parts discrepancy (m)',j,err)
        assert err<1e-7
if __name__=='__main__':
    assert __debug__
    isolated()
    direct()
