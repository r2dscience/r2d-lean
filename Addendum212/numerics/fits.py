"""Conditional linear fits. Residuals in half-round-trip metres."""
import numpy as np
from ranging import *

def rms(y):return np.sqrt(np.mean(y*y))
def design(g,tags):
    J=g['jac']
    cols=[]
    for k in tags:
        if k=='station':cols.extend([1.*(g['station']==i) for i in sorted(set(g['station']))])
        elif k=='offset':cols.append(np.ones_like(g['oc']))
        elif k=='mercury':cols.extend(J[:,[0,1,2,6,7,8]].T)
        elif k=='earth':cols.extend(J[:,[3,4,5,9,10,11]].T)
        elif k=='solar':cols.extend(J[:,14:].T)
        elif k=='block':cols.extend([1.*(np.floor((g['t']-g['t'].min())/88)==i) for i in range(17)])
        elif k=='time':cols.append((g['t']-4800)/700.)
        elif k=='path':cols.append(g['path'])
        elif k=='shap':cols.append(g['shap'])
        elif k=='plasma':
            a,b=g['P'],(g['A']+g['B'])/2
            ang=np.arccos(dot(unit(a),unit(b)))
            cols.append(ang*AU*norm(a-b)/norm(np.cross(a,b)))
        elif k=='precess':
            for obj,u in [(g['P'],g['u']),((g['A']+g['B'])*.5,-g['u'])]:
                n=unit(np.cross(obj, g['V'] if obj is g['P'] else earth(g['t'])[1]-sp(10,g['t'],True)[1]))
                cols.append(dot(u,np.cross(n,obj))*(g['t']-4800)*1e-12)
        else:raise ValueError(k)
    return np.column_stack(cols)
def phase(g):
    return np.arccos(np.clip((p/norm(g['P'])-1)/e0,-1,1))*np.sign(dot(g['P'],g['V']))
base=['station','mercury','earth','solar']
def basis(g,tags):
    X=design(g,[j for j in tags if j not in ('frame','separate')])
    if 'frame' in tags:
        t0=(g['ta'].min()+g['tb'].max())/2
        from model import helio
        r,v=helio(3,np.array([t0]))
        a=unit(r)[0]
        b=np.cross(unit(np.cross(r,v))[0],a)
        j=g['jac']
        X=np.column_stack([X,j[:,3:6]@a,j[:,9:12]@a,j[:,9:12]@b])
    if 'separate' in tags:X=np.column_stack([X,g['emb'],g['path']])
    return X
def cv(g,tags,sig,test,tol=1e-10):
    X=basis(g,tags)
    Z=np.column_stack([g['oc'],g[sig]])
    normx=np.linalg.norm(X[~test],axis=0)
    xx=X[:,normx>0]/normx[normx>0]
    B,_,rk,w=np.linalg.lstsq(xx[~test],Z[~test],rcond=tol)
    y,s=(Z-xx@B).T
    coeff=lambda mask: (y[mask]@s[mask])/(s[mask]@s[mask])
    b0=coeff(~test)
    res=dict(rank=int(rk),n=int(test.sum()),b_train=b0,gain_train=rms(s[~test]),r0_train=rms(y[~test]),r1_train=rms((y-s)[~test]),rneg_train=rms((y+s)[~test]))
    if test.sum():
        res.update(b_test=coeff(test),r0=rms(y[test]),gain=rms(s[test]),r1=rms((y-s)[test]),rneg=rms((y+s)[test]),rfree=rms((y-s*b0)[test]))
    return res,y,s
