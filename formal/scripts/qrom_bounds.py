"""Cross-check the serial and parallel Lean QROM certificates by directed rounding.

The proof uses kernel arithmetic in Proof/Quantum/Hops/Certified.lean.
The parallel examples use Proof/Quantum/Bytes/ParallelExamples.lean.
"""

from fractions import Fraction as F
from math import isqrt

D = 2**144
K = 12
SCALE = 10**55
COMMON = 1278 * 2**70 // 1000
# slots, width, overflow, tau, squared-chord coefficient, cap, millionths
PROFILES = {
    "standard": (340000, 8192, 340000 * F(3, 8)**32, F(23953, 10000000),
                 F(75183, 12500), 1510010794081934257364, 499371),
    "automated": (32610000, 1, 0, F(709, 2500000),
                  F(601969, 100000), 1511416048067782716628, 498640),
}


def endpoint(value, upper, root=False):
    """Enclose a nonnegative rational or its square root on a fixed grid."""
    scaled = value * (SCALE**2 if root else SCALE)
    n = scaled.numerator // scaled.denominator
    if root:
        n = isqrt(n)
    return F(n + int(upper), SCALE)


def estimate(profile, q, upper):
    slots, width, overflow, tau, coeff, _, _ = profile
    h = (q + 812 + 2**K - 1) // 2**K
    a = endpoint(h**2 * coeff / (2 * D), upper)
    # Both polynomials are increasing on [0, 1]. These budgets stay in range.
    for _ in range(K):
        if not 0 <= a <= 1:
            raise ValueError("angle outside certificate range")
        a = endpoint(2 * a * (2 - a), upper)
    if not 0 <= a <= 1:
        raise ValueError("angle outside certificate range")
    scan = endpoint(F(2 * slots * q * width, D), upper, root=True)
    inner = tau + (1 - tau) * a * (2 - a) + scan + overflow
    return (endpoint(inner, upper, root=True) + F(2 * q, 2**128))**2


def parallel_estimate(profile, points, rounds, width, upper):
    """Enclose the complete byte-game bound, including signing and verifier costs."""
    slots, scan_width, overflow, tau, coeff, _, _ = profile
    work = min(points, rounds * width)
    q = max(1, work)
    structural = 2 * coeff * (rounds + 812) * (work + 812) / D
    scan = endpoint(F(2 * slots * q * scan_width, D), upper, root=True)
    inner = tau + structural + overflow + scan
    return (endpoint(inner, upper, root=True) + F(2 * q, 2**128))**2


def main():
    for name, profile in PROFILES.items():
        cap, millionths = profile[-2:]
        for q in (COMMON, cap, cap + 1):
            low, high = (estimate(profile, q, upper) for upper in (False, True))
            target = F(millionths, 10**6) if q == COMMON else F(1, 2)
            if not (low <= high and (high < target if q <= cap else low > target)):
                raise ArithmeticError((name, q, low, high, target))
            scale = 10**24
            print(f"{name} q={q}  [{int(low * scale)}, {int(high * scale) + 1}] / 10^24")

        for depth_bits, cutoff in [(40, {"standard": 2414, "automated": 287}),
                                   (59, {"standard": 379000, "automated": 377000})]:
            rounds, width = 2**depth_bits, 2**(80-depth_bits)
            low, high = (parallel_estimate(profile, 2**80, rounds, width, upper)
                         for upper in (False, True))
            if not low <= high < F(cutoff[name], 10**6):
                raise ArithmeticError((name, rounds, width, low, high))
            print(f"{name} at 2^80 points, 2^{depth_bits} rounds  "
                  f"[{int(low * scale)}, {int(high * scale) + 1}] / 10^24")


if __name__ == "__main__":
    main()
