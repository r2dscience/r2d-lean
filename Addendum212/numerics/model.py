"""Local first-order differential orbit and light-time design about DE421 or DE440s."""
from ranging import *
from scipy.interpolate import CubicSpline
from scipy.integrate import solve_ivp

def ray(A,P,N=48):
    """Length response of one leg at fixed endpoints in the same radial chart."""
    delta=A-P
    v=unit(delta)
    length=norm(delta)
    rmin=norm(P+mul(np.clip(-dot(P,v),0,length),v))
    assert rmin.min()>p/2
    z,w=np.polynomial.legendre.leggauss(N)
    r=P[:,None,:]+(1+z[None,:,None])*.5*delta[:,None,:]
    q=p/norm(r)-1
    h=x*(q-q**3)
    return .5*length*((h*dot(unit(r),v[:,None,:])**2)@w),rmin
def helio(k,t):
    y,v=sp(k,t,True)
    r,w=sp(10,t,True)
    return y-r,v-w
def accel(y,v):
    """δ acceleration for unit λ, including the derivative of the radial metric."""
    R=norm(y)
    q=p/R-1
    h=x*(q-q**3)
    hp=-(m/R**2)*(1-3*q**2)
    vr=dot(unit(y),v)
    return mul(-2*h*((dot(v,v)-vr**2)/R-mu/R**2)-hp*vr**2,unit(y))
def variational(g,step=.25,mid=None):
    # State responses about ephemeris trajectories. The fit controls the reference frame.
    times=np.vstack([g['t'],g['ta'],g['tb']])
    epochs=times.ravel()
    t0=(epochs.min()+epochs.max())/2 if mid is None else mid
    ts=np.arange(np.floor(epochs.min())-1,np.ceil(epochs.max())+2,step)
    N=len(ts)
    states=[helio(k,ts) for k in (1,3)]
    y,v=(np.stack(j,axis=1) for j in zip(*states))
    # Newtonian gradients including a set of planetary tides.
    mus={1:2.203186855e13,2:3.24858592e14,3:4.03503236e14,4:4.2828376e13,
         5:1.267127641e17,6:3.79405848e16,7:5.79456e15,8:6.83653e15}
    others={i:sp(i,ts)-sp(10,ts) for i in mus}
    def tensor(r):
        u=unit(r)
        return (np.eye(3)-3*u[:,:,None]*u[:,None,:])/norm(r)[:,None,None]**3
    J=np.zeros((N,6,6))
    F=np.zeros((N,6,4))
    for a,k in enumerate((1,3)):
        sl=slice(3*a,3*a+3)
        R=y[:,a];V=v[:,a]
        J[:,sl,sl]=-(mu+mus[k])*tensor(R)
        for j,z in others.items():
            if k==j:continue
            J[:,sl,sl]-=mus[j]*tensor(z-R)
            if j in [1,3]:
                J[:,sl,slice(3*(1-a),3*(1-a)+3)]=mus[j]*(tensor(z-R)-tensor(z))
        F[:,sl,a]=accel(R,V)
        F[:,sl,2]=-1e-9*mu*mul(norm(R)**(-3),R)
        # optional common solar quadrupole correction 1e-7, Sun ICRF pole
        ra,de=np.deg2rad([286.13,63.87])
        axis=np.array([np.cos(de)*np.cos(ra),np.cos(de)*np.sin(ra),np.sin(de)])
        j=dot(unit(R),axis)
        F[:,sl,3]=mul(1.5*1e-7*mu*695700000.**2/norm(R)**4,
                        mul(5*j*j-1,unit(R))-2*j[:,None]*axis)
    field=CubicSpline(ts,D**2*np.concatenate([J,F],axis=2))
    Y0=np.zeros((2,6,16))
    Y0[0,:,:6]=100*np.eye(6)
    Y0[1,:,6:12]=3*np.eye(6)
    def fun(t,s):
        r,v=s.reshape(2,6,16)
        k=field(t)
        z=k[:,:6]@r
        z[:,12:]+=k[:,6:]
        return np.stack([v,z]).ravel()
    result=np.zeros((len(epochs),6,16))
    for where,end in ((epochs<t0,epochs.min()),(epochs>=t0,epochs.max())):
        sol=solve_ivp(fun,(t0,end),Y0.ravel(),method='DOP853',dense_output=True,
                      rtol=2e-11,atol=5e-12,max_step=1.2)
        assert sol.success
        result[where]=sol.sol(epochs[where]).T.reshape(-1,2,6,16)[:,0]
    dm,da,db=result.reshape(3,-1,6,16)
    proj=lambda n,Y:np.einsum('bi,bij->bj',n,Y)
    return proj(g['u'],dm[:,:3])-.5*(proj(g['ua'],da[:,3:])+g['w'][:,None]*proj(g['ub'],db[:,3:]))
def compute(g,step=.25,mid=None):
    a,ba=ray(g['A'],g['P'])
    b,bb=ray(g['B'],g['P'])
    path=(a+g['w']*b)*.5
    jac=variational(g,step,mid)
    return dict(jac=jac,path=path,rmin=np.minimum(ba,bb),mer=jac[:,12],emb=jac[:,13],
                joint=jac[:,12]+jac[:,13]+path)
