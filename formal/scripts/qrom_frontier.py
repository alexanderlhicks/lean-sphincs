"""Forecasts for prospective all-ledger certificates. No security theorem is assumed proved.

Run beside qrom_bounds.py. The constants, square roots and comparisons use rational
arithmetic. The forecasts keep the current exchange, scan overflow and secret costs.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb

from qrom_bounds import D, PROFILES, endpoint, estimate, parallel_estimate


@lru_cache(None)
def moment(n, m, i, j=0):
    # E[binom(L,i) binom(L',j)] for two distinct bins.
    return F(comb(n, i + j) * comb(i + j, i), m**(i+j))


def power_mean(n, m):
    # Newton coefficients of l^16, the number of onto maps to j labels.
    def onto(j):
        return sum((-1)**(j-i) * comb(j, i) * i**16 for i in range(j+1))
    return m * sum(onto(j) * moment(n, m, j) for j in range(1, 17)) / 2**44


def clipped(n, m, limit):
    # Certificate/Moments.lean, clipMeanUp, clipMeanLo and clipSecondUp.
    def terms(j, r):
        return [(j+t, (-1)**t * comb(j-1+t, t)) for t in range(r)]

    def mean(j, r):
        return sum(b * moment(n, m, i) for i, b in terms(j, r))

    def pair(j, k):
        return sum(b * c * moment(n, m, i, h)
                   for i, b in terms(j, 7) for h, c in terms(k, 7))

    def w(j):
        return F(j**16, 2**44)

    cells = range(1, limit+1)
    diff = {j: w(j) - w(j-1) for j in cells}
    lo, hi = (m * sum(diff[j] * mean(j, r) for j in cells) for r in (8, 7))
    diag = m * sum((w(j)**2 - w(j-1)**2) * mean(j, 7) for j in cells)
    off = m * (m-1) * sum(diff[j] * diff[k] * pair(j, k) for j in cells for k in cells)
    return lo, hi, diag + off - lo**2


def forecast(n, m):
    full = power_mean(n, m)
    lo, hi, var = clipped(n, m, 7)
    assert 0 <= lo <= hi and lo <= full and var >= 0
    # For X = cover and Y = clipLoad 7, (X-t)+ <= (Y-t)+ + X-Y.
    def excess(t):
        z = hi - t
        return (z + endpoint(z*z + var, True, root=True)) / 2 + full - lo

    # The actual opened-leaf coverage divided by D is at most n / 2^38.
    # With f = (1-p_max)^2, the proposed serial and parallel costs are
    # max(6,2X)/f and max(8,4X)/f respectively.
    factor = (1 - F(n, 2**38))**2
    return full, (6 + 2 * excess(3)) / factor, (8 + 4 * excess(2)) / factor


def upper(x, places=9):
    scale = 10**places
    scaled = x * scale
    a, b = divmod(-(-scaled.numerator // scaled.denominator), scale)
    return f"{a}.{b:0{places}d}"


def check_small_ledgers():
    """Compare the moments and proposed bounds with exhaustive finite averages."""
    for n, m in ((0, 2), (6, 3), (9, 2)):
        samples = list(product(range(m), repeat=n))

        def mean(f):
            return sum(map(f, samples)) / len(samples)

        def load(row, limit):
            return F(sum(min(row.count(j), limit)**16 for j in range(m)), 2**44)

        full, serial, batch = forecast(n, m)
        lo, hi, var = clipped(n, m, 7)
        mu = mean(lambda row: load(row, 7))
        assert mean(lambda row: load(row, n)) == full
        assert lo <= mu <= hi
        assert mean(lambda row: (load(row, 7)-mu)**2) <= var
        factor = (1 - F(n, 2**38))**2
        for base, slope, cost in ((6, 2, serial), (8, 4, batch)):
            assert mean(lambda row: max(F(base), slope*load(row, n))) <= cost * factor


def main():
    check_small_ledgers()
    print("Planning only. Prospective all-ledger formulas, rounded upward.")
    for name, m in (("standard", 2**20), ("automated", 2**28)):
        profile = PROFILES[name]
        n, width, overflow = profile[:3]
        full, serial, batch = forecast(n, m)
        print(name, "E[cover]", upper(full), "serial", upper(serial), "batch", upper(batch))
        candidate = (n, width, overflow, F(0), serial, *profile[5:])
        parallel = (n, width, overflow, F(0), batch/2, *profile[5:])
        print("  serial 2^64", upper(estimate(candidate, 2**64, True)))
        for d in (40, 59):
            budget = 2**80, 2**d, 2**(80-d)
            current = parallel_estimate(profile, *budget, True)
            new = parallel_estimate(parallel, *budget, True)
            assert new < current
            print(f"  parallel 2^80, depth 2^{d}", upper(new))
        scan = endpoint(F(2 * n * 2**80 * width, D), True, root=True)
        print("  at 2^80, exchange", upper(scan, 12), "overflow", upper(overflow, 12))


if __name__ == "__main__":
    main()
