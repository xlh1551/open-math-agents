"""Check the Bluestar53 modular exclusions and profile the representative lifts."""
from argparse import ArgumentParser
from collections import Counter
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

parser = ArgumentParser(description=__doc__)
parser.add_argument("sibling_directory", nargs="?", help="accepted for release-script compatibility")
parser.add_argument("--profile", action="store_true", help="include per-row test counts")
args = parser.parse_args()

MINIMUM = {11: 12, 17: 9, 19: 13, 53: 18, 79: 12}
HEIGHT = 511705088 * 1024
LEVELS = range(1, 6)
PRIMES = [
    k for k in range(3, 2**9, 2)
    if all(k % d for d in range(3, isqrt(k) + 1, 2))
]
WEIGHT = {s: (s**1024).bit_length() - 1 for s in MINIMUM}
assert tuple(WEIGHT.values()) == (3542, 4185, 4349, 5865, 6455)


def fixed_power(base, modulus, bits, exponent):
    assert 0 <= exponent < 2**bits
    if bits == 0:
        return 1 % modulus
    return (fixed_power(base, modulus, bits - 1, exponent // 2)**2
            * base**(exponent % 2)) % modulus


def evaluate(x, y, xr, yr):
    return (yr + 1) * (x + 1) + (y + 1) * (xr + 1)


def direct_hits(x, y, p, cap, periods):
    """Exhaust all exponents using consecutive powers modulo p^7."""
    modulus = p**7
    levels = [set() for _ in LEVELS]
    xr = yr = 1
    for ell in range(cap + 1):
        value = evaluate(x, y, xr, yr)
        assert value % modulus, (p, ell)
        for hits, period in zip(levels, periods, strict=True):
            if value % p:
                break
            hits.add(ell % period)
            value //= p
        xr, yr = xr * x % modulus, yr * y % modulus
    assert xr == pow(x, cap + 1, modulus) and yr == pow(y, cap + 1, modulus)
    return levels


def lift_hits(s, t, k, multiplicity, p, cap):
    """Run the fixed-width exponentiation and compare every lifted residue."""
    modulus = p**7
    scale = (1 << t) * k**(multiplicity - 1)
    dyadic = s % modulus
    for _ in range(t):
        dyadic = dyadic**2 % modulus
    x = fixed_power(dyadic, modulus, 9, k**(multiplicity - 1))
    y = fixed_power(x, modulus, 9, k)
    assert x == pow(s, scale, modulus) and y == pow(s, scale * k, modulus)

    odd_part = p - 1
    while odd_part % 2 == 0:
        odd_part //= 2
    periods = [odd_part * p**(level - 1) for level in LEVELS]
    expected = direct_hits(x, y, p, cap, periods)
    old = {0}
    period = 1
    tests, survivors = [], []
    for level, new_period, direct in zip(LEVELS, periods, expected, strict=True):
        modulus = p**level
        assert pow(x, new_period, modulus) == pow(y, new_period, modulus) == 1
        step, remainder = divmod(new_period, period)
        assert remainder == 0
        candidates = {
            a + period * digit
            for a in old
            for digit in range(min(step, (cap - a) // period + 1))
        }
        assert all(0 <= r <= cap and r < new_period for r in candidates)
        live = set()
        for r in candidates:
            xr = fixed_power(x, modulus, 17, r)
            yr = fixed_power(y, modulus, 17, r)
            fixed = evaluate(x, y, xr, yr) % modulus
            direct_value = evaluate(x, y, pow(s, scale * r, modulus),
                                    pow(s, scale * k * r, modulus)) % modulus
            assert fixed == direct_value, (s, t, k, multiplicity, p, level, r)
            if fixed == 0:
                live.add(r)
        assert live == direct, (s, t, k, multiplicity, p, level)
        tests.append(len(candidates))
        survivors.append(len(live))
        old, period = live, new_period
    assert not old
    return tests, survivors


rows, maximum, direct_tests, diagonal = Counter(), Counter(), Counter(), Counter()
tests_by_level, hits_by_level, tests_by_base = Counter(), Counter(), Counter()
rows_by_base, tests_by_t, row_profiles = Counter(), Counter(), {}
for multiplicity in (1, 2):
    for s, start in MINIMUM.items():
        weight = WEIGHT[s]
        assert HEIGHT < weight * 2**start * (2**9)**2
        assert HEIGHT < weight * 2**28 * 3**2
        for t in range(start, 28):
            for k in PRIMES:
                cap = HEIGHT // (weight * 2**t * k**multiplicity)
                eligible = k < cap if multiplicity == 1 else cap >= 3
                if not eligible:
                    continue
                assert k < 2**9 and 3 <= cap < 2**17
                rows[multiplicity] += 1
                maximum[multiplicity] = max(maximum[multiplicity], cap)
                rows_by_base[multiplicity, s] += 1

                # For p=s, positive k and ell give two zero bases modulo p.
                assert pow(s, 2**t * k**(multiplicity - 1), s) == 0
                assert evaluate(0, 0, 0, 0) % s == 2
                diagonal[multiplicity] += 1

                count = 0
                for p in MINIMUM:
                    if p == s:
                        continue
                    tests, hits = lift_hits(s, t, k, multiplicity, p, cap)
                    direct_tests[multiplicity] += cap + 1
                    count += sum(tests)
                    for level, tested, live in zip(LEVELS, tests, hits, strict=True):
                        tests_by_level[multiplicity, level] += tested
                        hits_by_level[multiplicity, level] += live
                tests_by_base[multiplicity, s] += count
                tests_by_t[multiplicity, s, t] += count
                row_profiles[multiplicity, s, t, k] = cap, count

assert rows == diagonal == {1: 769, 2: 483}
assert maximum == {1: 81514, 2: 27171}
assert direct_tests == {1: 3755888, 2: 507132}
expected_tests = {
    1: [43320, 13404, 2049, 219, 19],
    2: [18252, 2640, 317, 37, 7],
}
expected_hits = {1: [707, 432, 116, 17, 0], 2: [344, 110, 18, 4, 0]}
for multiplicity in (1, 2):
    level_counts = [tests_by_level[multiplicity, level] for level in LEVELS]
    hit_counts = [hits_by_level[multiplicity, level] for level in LEVELS]
    assert level_counts == expected_tests[multiplicity] and hit_counts == expected_hits[multiplicity]
    total = sum(level_counts)
    assert total == sum(tests_by_base[multiplicity, s] for s in MINIMUM)
    print("Multiplicity", multiplicity, "rows", rows[multiplicity], "maximum cap", maximum[multiplicity],
          "direct tests", direct_tests[multiplicity], "diagonal rows", diagonal[multiplicity])
    print("Lift tests", total, "by level", level_counts, "survivors", hit_counts)
    for s in MINIMUM:
        print("Base", s, "rows", rows_by_base[multiplicity, s], "lift tests", tests_by_base[multiplicity, s])
        if args.profile:
            print("Dyadic exponent loads", {
                t: tests_by_t[multiplicity, s, t]
                for t in range(MINIMUM[s], 28) if (multiplicity, s, t) in tests_by_t
            })
if args.profile:
    print("Row\tmultiplicity\tbase\tdyadic_exponent\tprime\tcap\tlift_tests")
    for row, profile in sorted(row_profiles.items()):
        print("Row", *row, *profile, sep="\t")
print("Arithmetic exclusions verified")
