"""Independent finite checks accompanying the discussion in R²D Addendum 250.

Run with Python 3.9 or newer. No external packages or network access.
    python3 R2D-Quartic-Reciprocity-Check.py
    python3 R2D-Quartic-Reciprocity-Check.py --csv quartic.csv

Compare three integer sequences through 104743, the 10,000th odd prime.
  A. Fixed roots of x^4 = 2 and y^2 = 2, followed by the degree-two Euler
     recurrence with determinant chi_4.
  B. The exact q-expansion of eta(16z)^4 / (eta(8z) eta(32z)).
  C. The signed sum over u^2 + 16 v^2, with u positive and odd.
The three methods never use each other's coefficients. A finite numerical check
does not establish an all-prime identity or a general Langlands correspondence.

References
  https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/256/1/c/a/
  https://www.math.mcgill.ca/goren/GS/Galois_Representations.pdf
  https://dlmf.nist.gov/27.14
"""
import argparse
import csv
from collections import Counter
from math import gcd, isqrt

LIMIT = 104743


def odd_primes(limit):
    sieve = bytearray([1]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            for m in range(p * p, limit + 1, p):
                sieve[m] = 0
    return [p for p in range(3, limit + 1, 2) if sieve[p]]


def root_count(p, degree, a=2):
    """Number of solutions to x^degree = a in the prime field."""
    if a % p == 0:
        return 1
    g = gcd(p - 1, degree)
    return g if pow(a, (p - 1) // g, p) == 1 else 0


def chi4(p):
    return 1 if p % 4 == 1 else -1


def root_data(p, a=2):
    n4 = root_count(p, 4, a)
    n2 = root_count(p, 2, a)
    return n4, n2, n4 - n2


def euler_coefficients(primes, limit):
    """Expand the odd Euler factors of 1 / (1 - trace*T + determinant*T^2)."""
    coefficients = [1] * (limit + 1)
    for p in primes:
        trace = root_data(p)[2]
        previous, value = 1, trace
        pk = p
        while pk <= limit:
            for n in range(pk, limit + 1, pk):
                if n % (p * pk):
                    coefficients[n] *= value
            previous, value = value, trace * value - chi4(p) * previous
            pk *= p
    return coefficients


def pentagonal(step, degree):
    """Sparse integer series for E(t^step) via Euler's pentagonal identity."""
    yield 0, 1
    k = 1
    while step * k * (3 * k - 1) // 2 <= degree:
        for sign in (-1, 1):
            exponent = step * k * (3 * k + sign) // 2
            if exponent <= degree:
                yield exponent, (-1)**k
        k += 1


def product(series, step, degree):
    result = [0] * (degree + 1)
    for k, value in pentagonal(step, degree):
        for j in range(min(len(series), degree + 1 - k)):
            result[j + k] += series[j] * value
    return result


def eta_quotient(limit):
    """Put t = q^8. Divide q E(t^2)^4 by E(t) E(t^4) as formal series."""
    degree = (limit - 1) // 8
    num = [1]
    for _ in range(4):
        num = product(num, 2, degree)
    den = product(product([1], 4, degree), 1, degree)
    nonzero = [(j, v) for j, v in enumerate(den) if j and v]
    quotient = []
    for n, value in enumerate(num):
        for k, c in nonzero:
            if k > n:
                break
            value -= c * quotient[n - k]
        quotient.append(value)
    result = [0] * (limit + 1)
    result[1::8] = quotient
    return result


def theta_coefficients(limit):
    """Sum over positive odd u and every integer v, pairing v and -v."""
    coeffs = [0] * (limit + 1)
    for u in range(1, isqrt(limit) + 1, 2):
        for v in range(isqrt((limit - u*u) // 16) + 1):
            coeffs[u*u + 16*v*v] += 1 if not v else 2 * (-1)**v
    return coeffs


def check_permutations():
    """The eight transformations k -> slope*k+offset of the four labels.
    In the signed basis e_0-e_2, e_1-e_3, recover trace and determinant.
    Adding two to the offset negates both columns and retains the determinant.
    """
    unit = ((1, 0), (0, 1), (-1, 0), (0, -1))
    for slope in (1, -1):
        for offset in range(4):
            f = [(slope * k + offset) % 4 for k in range(4)]
            x, y = unit[f[0]]
            u, v = unit[f[1]]
            fixed = sum(f[k] == k for k in range(4))
            fixed_pairs = sum(f[k] % 2 == k for k in range(2))
            if x + v != fixed - fixed_pairs or x * v - y * u != slope:
                raise ValueError((slope, offset))
            for k in (0, 1):
                if unit[(f[k]+2) % 4] != tuple(-z for z in unit[f[k]]):
                    raise ValueError('Half-turn check failed')


def check_sample_twist(primes):
    """A numerical illustration of the finite-sample construction.
    Build d by CRT with a nonsquare at each of the first 30 odd primes.
    """
    d, modulus = 0, 1
    for p in primes:
        a = next(i for i in range(2, p) if pow(i, (p-1)//2, p) == p-1)
        d += modulus * ((a-d) * pow(modulus, -1, p) % p)
        modulus *= p
    for p in primes:
        if root_data(p, 2*d*d)[2] != -root_data(p)[2]:
            raise ValueError(('twist', p))
    print('Simultaneous quadratic twist verified for', len(primes), 'odd primes.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--csv', help='Optional new CSV file with one row per odd prime')
    args = parser.parse_args()
    check_permutations()
    primes = odd_primes(LIMIT)
    if len(primes) != 10000 or primes[-1] != LIMIT:
        raise ValueError('Prime range failed')
    arithmetic = euler_coefficients(primes, LIMIT)
    modular = eta_quotient(LIMIT)
    theta = theta_coefficients(LIMIT)
    for n in range(1, LIMIT+1, 2):
        if not arithmetic[n] == modular[n] == theta[n]:
            raise ValueError((n, arithmetic[n], modular[n], theta[n]))
    print('All 8 signed permutations passed.')
    print('Independent coefficient sequences: roots, eta product, signed theta sum.')
    print('Matched all', len(primes), 'odd primes through', LIMIT)
    print('Matched all', (LIMIT+1)//2, 'odd indices, including 1.')
    print('Trace counts', dict(sorted(Counter(arithmetic[p] for p in primes).items())))
    for p in (17, 73):
        roots = [[x for x in range(p) if pow(x, d, p) == 2] for d in (4, 2)]
        if tuple(map(len, roots)) != root_data(p)[:2]:
            raise ValueError(p)
        print('p =',p, 'fourth roots',roots[0], 'square roots',roots[1],
              'trace',arithmetic[p], 'determinant',chi4(p))
    check_sample_twist(primes[:30])
    if args.csv:
        with open(args.csv, 'x', encoding='utf-8', newline='') as handle:
            out = csv.writer(handle)
            out.writerow(['p','fourth_roots','square_roots','trace','chi4','eta_coefficient','theta_coefficient'])
            for p in primes:
                out.writerow([p,*root_data(p),chi4(p),modular[p],theta[p]])


if __name__ == '__main__':
    main()
