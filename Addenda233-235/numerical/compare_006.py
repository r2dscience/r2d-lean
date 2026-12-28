"""Numerical consistency check. Compute the spectral readings first,
then compute log indices by integer count matrices. No certified tail bound.
Run with OPENBLAS_NUM_THREADS=1 for reproducibility of numerical rounding.
"""
import numpy as np
import spectral_006 as ref
from verify import contact

def compare():
    ratios=range(2,13)
    a=4
    ref.PAIRS=[(a,a*n) for n in ratios]
    width=.078
    assert width<np.log(13/12)
    gamma=ref.read_ordinates()
    Y=ref.compute(gamma,192,width)
    Z=ref.compute(gamma,256,width)
    H=[contact(a,n) for n in ratios]
    exact=np.log(np.array(H,dtype=float))
    print('a = 4. Window width 0.078. First 320 positive ordinates from Evaluation 006.')
    print('n   b    index       log index        80 zeros       160 zeros      320 zeros       difference')
    for i,(n,h) in enumerate(zip(ratios,H)):
        print(f'{n:2} {a*n:3} {h:8} {exact[i]:15.9f}',*(f'{Y[i,t-1]:15.9f}' for t in [80,160,320]),f'{Y[i,-1]-exact[i]:+12.3e}')
    print('Max absolute discrepancies from log index at 80, 160, 320:')
    print(*(f'{np.max(np.abs(Y[:,t-1]-exact)):.4e}' for t in [80,160,320]))
    print('Largest change in partial sums between 192 and 256 nodes:',format(np.max(np.abs(Z-Y)),'.3e'))
    print('No certified bound on the uncomputed terms. Values near zero are signed residuals.')
    assert np.max(np.abs(Z-Y))<1e-9
    assert np.max(np.abs(Y[:,-1]-exact))<1e-5
if __name__=='__main__':compare()
