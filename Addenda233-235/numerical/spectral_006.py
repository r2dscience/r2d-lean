"""Numerical cross-check of Evaluation 006, from zeta ordinates to the test values.
Requires NumPy. Optional --fresh recomputes the ordinates with mpmath.
No prime list, factorization or target values enter the spectral calculation.
"""
import argparse
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import leggauss

PAIRS = [(4, 6), (4, 8), (4, 12), (4, 16), (4, 24)]
L = 0.15
N = 320

def read_ordinates(fresh=False):
    if fresh:
        import mpmath as mp
        mp.mp.dps = 24
        return np.array([float(mp.im(mp.zetazero(i))) for i in range(1, N+1)])
    rows = np.loadtxt(Path(__file__).with_name("006-ordinates.txt"))
    assert np.array_equal(rows[:, 0], np.arange(1, N+1))
    assert np.all(np.diff(rows[:, 1]) > 0)
    return rows[:, 1]

def compute(gamma, nodes, width=L):
    """Gauss-Legendre on the full support. Return all partial sums."""
    x, weights = leggauss(nodes)
    t, dt = width*x/2, width*weights/2
    w = np.exp(-4*x*x/(1-x*x))
    v = np.exp(t)
    mu, nu, volume = dt@w, dt@(v*w), dt@(v*w*w)
    fourier = np.exp(np.outer(0.5+1j*gamma, t)) @ (dt*w)
    powers = np.abs(fourier)**2
    results = []
    for a, b in PAIRS:
        gap = np.log(b/a)
        assert gap > width
        # Positive displacement, trivial Galois level.
        kernel = 1/(-np.expm1(-2*(gap + t[None,:] - t[:,None])))
        arch = a * ((dt*w*v) @ kernel @ (dt*w))
        cross = 2*np.sqrt(a*b)*np.cumsum(powers*np.cos(gamma*gap))
        results.append(((a+b)*mu*nu - cross - arch)/volume)
    return np.array(results)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true')
    g = read_ordinates(parser.parse_args().fresh)
    y = compute(g, 192)
    b = compute(g, 256)
    scale = np.max(np.abs(y - b))
    # The comparison is performed only after every spectral value is computed.
    target = np.array([0, 4*np.log(2), 4*np.log(3), 4*np.log(2), 0])
    print("Smooth profile of width 0.15, at the trivial Galois level.")
    print("                           Positive ordinates")
    print("  (a,b)          40           80          160          320         target")
    for i,pair in enumerate(PAIRS):
        print("%8s"%str(pair),*(f"{x:12.8f}" for x in [*y[i,[39,79,159,319]],target[i]]))
    print("Maximum change, 192 vs 256 quadrature nodes: %.2e"%scale)
    print("Maximum discrepancy at 320 positive ordinates: %.2e"%np.max(np.abs(y[:,-1]-target)))
    print("Numerical checks only. There is no certified tail bound.")
    assert scale<1e-9
    assert np.max(np.abs(y[:,-1]-target))<1e-6
if __name__=='__main__':
    main()
