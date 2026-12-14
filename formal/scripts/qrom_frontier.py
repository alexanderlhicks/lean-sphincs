"""Check the all-history and root-exchange certificates with rational enclosures."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb

from qrom_bounds import D, K, PROFILES, endpoint, estimate, parallel_estimate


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
    # With f = (1-p_max)^2, the serial and parallel costs are
    # max(6,2X)/f and max(8,4X)/f respectively.
    factor = (1 - F(n, 2**38))**2
    return full, (6 + 2 * excess(3)) / factor, (8 + 4 * excess(2)) / factor


def upper(x, places=9):
    scale = 10**places
    scaled = x * scale
    a, b = divmod(-(-scaled.numerator // scaled.denominator), scale)
    return f"{a}.{b:0{places}d}"


def check_small_ledgers():
    """Compare the moments and bounds with exhaustive finite averages."""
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



# Rounded Lean coefficients, three probability certificates and two root certificates.
CHECKS = {
    "standard": (20, 6135785405, 8340127982, 93698, 17883, 260646385, 93631000, 530065),
    "automated": (28, 6039929382, 8165926907, 92167, 2368, 255187097, 92159319, 489355),
}


def root_bound(profile, q, x, requests):
    n, width, overflow = profile[:3]
    scan = F(2 * min(n, requests) * q * width, D)
    price = endpoint(scan, True, root=True) if scan else 0
    return (endpoint(x + overflow, True, root=True) + price + F(2 * q, 2**128))**2


CHORD = {
    "standard": {59: 243664295, 60: 453353933},
    "automated": {59: 238907181, 60: 445253447},
}


def check_scans():
    # The interval belongs to the comparison. The byte signer's counter is unchanged.
    block = F(36716, 100000)
    assert F(255, 256)**256 <= block
    # Profile, work, depth, scan blocks, certified upper bound.
    rows = (
        ("standard", 0, None, 128, F(1815, 10**40)),
        ("standard", 2**32, None, 71, F(14481, 10**27)),
        ("standard", 2**64, None, 37, F(93623173, 10**12)),
        ("standard", 2**80, 2**40, 34, F(523249, 10**12)),
        ("standard", 2**80, 2**59, 28, F(243663401, 10**9)),
        ("standard", 2**80, 2**60, 27, F(453352625, 10**9)),
        ("automated", 0, None, 0, F(1786, 10**40)),
        ("automated", 2**32, None, 0, F(5510, 10**27)),
    )
    for name, q, depth, blocks, cap in rows:
        slots, width, overflow = PROFILES[name][:3]
        cs, cp = (F(x, 10**9) for x in CHECKS[name][1:3])
        if depth is None:
            k = K if q == 2**64 else 0
            h = (q + 812 + 2**k - 1) // 2**k
            a = endpoint(h*h*cs / (2*D), True)
            for _ in range(k):
                assert 0 <= a <= 1
                a = endpoint(2*a*(2-a), True)
            assert 0 <= a <= 1
            x = a*(2-a)
        else:
            cost = cp * (depth + 812) * (q + 812) / D
            assert 0 <= cost <= 2
            x = cost * (1 - cost/4)
        old = root_bound((slots, width, overflow), q, x, slots)
        if name == "standard":
            def price(n):
                return root_bound((slots, 256*n, slots * block**n), q, x, slots)

            value = price(blocks)
            assert value == min(map(price, range(1, 129))) and value < old
        else:
            value = old
        assert value < cap
        print(name, "work", q, "depth", depth, "scan blocks", blocks,
              "upper bound", upper(value, 44 if q == 0 else 30 if q == 2**32 else 12))


def check_many():
    # The two hash implementations are charged at their proved permutation costs.
    # Auxiliary requests regenerate that user's key before signing.
    # The automated signer keeps every digest. Only the first attempt is charged.
    full_search = 17180011332
    one_attempt = full_search - (2**32 - 1)
    assert one_attempt == 12885044037
    for name, key, sign, total, cap, full_bits, full_limit, short_extra, short_limit in (
        ("standard", 565258, full_search, 18820593420343562870, 6237204,
         72, 42263434, 72000000000000, 2128955),
        ("automated", 144703488, full_search, 54604116900758671360, 51668603,
         66, 93161461, 72000000000000, 2072370),
        ("automated", 144703488, one_attempt, 45640348357401871360, 36100159,
         66, 64353358, 53378962182144, 1544626),
    ):
        label = name + (" (one attempt)" if sign == one_attempt else "")
        slots = PROFILES[name][0]
        assert total == 2**64 + 63*key + 64*slots*(key + sign)
        cs = F(CHECKS[name][1], 10**9)
        h = (total + 812 + 2**K - 1) // 2**K
        a = endpoint(h*h*cs / (2*D), True)
        for _ in range(K):
            assert 0 <= a <= 1
            a = endpoint(2*a*(2-a), True)
        assert 0 <= a <= 1
        profile = PROFILES[name]
        if name == "standard":
            profile = slots, 256*37, slots * F(36716, 100000)**37
        value = 64 * root_bound(profile, total, a*(2-a), slots)
        assert value < F(cap, 10**9)
        print(label, "64 users, 2^64 direct points", upper(value, 12))

        cp = F(CHECKS[name][2], 10**9)
        for bits, requests, extra, limit in (
            (full_bits, 64*slots, total - 2**64, full_limit),
            (80, 4096, short_extra, short_limit),
        ):
            assert 63*key + requests*(key + sign) <= extra
            work = 2**bits + extra
            depth = 2**40 + extra
            x = cp * (depth + 812) * (work + 812) / D
            value = 64 * root_bound(profile, work, x, slots)
            assert value < F(limit, 10**9)
            print(label, "64 users, depth 2^40, points exponent", bits,
                  "aggregate requests", requests, upper(value, 12))


def check_limited():
    profile = PROFILES["automated"]
    slots = profile[0]
    key = 144703488
    sign = 12885044037 - 3*(2**32 - 768000)
    assert sign == 2446149
    for bits, requests, cached, cap in (
        (64, 64*slots, False, 6096215), (66, 64*slots, False, 533269),
        (72, 64*slots, False, 33989908), (80, 4096, False, 48695),
        (64, 64*slots, True, 5901462), (66, 64*slots, True, 8832),
        (72, 64*slots, True, 565157), (80, 64*slots, True, 144679858),
        (80, 4096, True, 31863),
    ):
        extra = 63*key + requests*(sign if cached else key + sign)
        work = 2**bits + extra
        if bits == 64:
            h = (work + 812 + 2**K - 1) // 2**K
            a = endpoint(h*h*F(CHECKS["automated"][1], 10**9) / (2*D), True)
            for _ in range(K):
                assert 0 <= a <= 1
                a = endpoint(2*a*(2-a), True)
            assert 0 <= a <= 1
            structural = a*(2-a)
        else:
            depth = 2**40 + extra
            structural = F(CHECKS["automated"][2], 10**9) * (depth + 812) * (work + 812) / D
        value = 64 * root_bound(profile, work, structural, slots) + F(1, 2**176)
        assert value < F(cap, 10**9)
        print("automated bounded WOTS+C, cached keys", cached, "64 users, points exponent", bits,
              "aggregate requests", requests, upper(value, 12))


def check_pruned():
    # Union over parameter, root, message and all starting randomizers.
    assert 255**200 * 2 <= 256**200
    assert 896*200 == 179200
    assert 896 - (3*144 + 288) == 176
    slots = 340000
    sign = 17180011332 - (2**32-179200) - 3*(2**32-768000)
    assert sign == 2625348
    for bits, requests, blocks, cap in (
        (64, 64*slots, 37, 5991921), (72, 64*slots, 38, 6631),
        (80, 64*slots, 32, 1696531), (80, 4096, 34, 33809),
    ):
        extra = 63*565258 + requests*sign
        work = 2**bits + extra
        if bits == 64:
            h = (work + 812 + 2**K - 1) // 2**K
            a = endpoint(h*h*F(CHECKS["standard"][1], 10**9) / (2*D), True)
            for _ in range(K):
                assert 0 <= a <= 1
                a = endpoint(2*a*(2-a), True)
            assert 0 <= a <= 1
            structural = a*(2-a)
        else:
            depth = 2**40 + extra
            structural = F(CHECKS["standard"][2], 10**9) * (depth + 812) * (work + 812) / D
        profile = slots, 256*blocks, slots * F(36716, 100000)**blocks
        value = 64 * root_bound(profile, work, structural, slots) + F(1, 2**175)
        assert value < F(cap, 10**9)
        print("standard cached, 64 users, points exponent", bits,
              "aggregate requests", requests, upper(value, 12))


def check_counter_tail():
    # Every 58-byte prefix, including prefixes never produced by honest keys.
    accepted = 12971737023669964696945882972726250491320
    assert 1720 * accepted >= 2**144
    assert 2 * 1719**1200 <= 1720**1200
    assert 1200 * 640 == 768000 < 2**32
    assert 640 - 8*58 == 176


def main():
    check_counter_tail()
    check_limited()
    check_pruned()
    check_many()
    check_scans()
    check_small_ledgers()
    for name, (bits, cs, cp, serial, shallow, deep, rs, rp) in CHECKS.items():
        profile = PROFILES[name]
        n, width, overflow = profile[:3]
        _, exact_s, exact_p = forecast(n, 2**bits)
        cs, cp = F(cs, 10**9), F(cp, 10**9)
        assert exact_s <= cs and exact_p <= cp
        candidate = (n, width, overflow, F(0), cs, *profile[5:])
        parallel = (n, width, overflow, F(0), cp/2, *profile[5:])
        q = 2**64
        assert estimate(candidate, q, True) < F(serial, 10**9)
        for d, target in ((40, shallow), (59, deep)):
            value = parallel_estimate(parallel, 2**80, 2**d, 2**(80-d), True)
            assert value < F(target, 10**9)
            print(name, "all-history depth", d, upper(value))
        for d, target in CHORD[name].items():
            cost = cp * (2**d + 812) * (2**80 + 812) / D
            assert 0 <= cost <= 2
            x = cost * (1 - cost/4)
            bound = root_bound(profile, 2**80, x, n)
            assert bound < F(target, 10**9)
            assert bound < root_bound(profile, 2**80, cost, n)
            print(name, "chord, work 2^80, depth exponent", d, upper(bound, 12))
        h = (q + 812 + 2**K - 1) // 2**K
        a = endpoint(h*h*cs / (2*D), True)
        for _ in range(K):
            assert 0 <= a <= 1
            a = endpoint(2*a*(2-a), True)
        assert 0 <= a <= 1
        batch = cp * (2**40 + 812) * (2**80 + 812) / D
        for work, x, target in ((q, a*(2-a), rs), (2**80, batch, rp)):
            result = root_bound(profile, work, x, n)
            assert result < F(target, 10**12)
            assert root_bound(profile, work, x, n+1) == result
            zero = (endpoint(x + overflow, True, root=True) + F(2*work, 2**128))**2
            assert root_bound(profile, work, x, 0) == zero < result
            print(name, "root exchange, work exponent", work.bit_length()-1, upper(result, 12))


if __name__ == "__main__":
    main()
