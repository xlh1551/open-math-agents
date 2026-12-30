"""Check the finite arithmetic used by Angelica53.

Run with Python 3. The optional ember-next path is accepted for the common
release interface. This checker needs no sibling files.
"""
from math import gcd, isqrt
import sys


def main():
    if not __debug__ or len(sys.argv) > 2:
        raise SystemExit('Usage: python3 -B check.py [ember-next] (assertions enabled)')

    weights = {11: 3542, 17: 4185, 19: 4349, 53: 5865, 79: 6455}
    levels = {11: 12, 17: 9, 19: 13, 53: 18, 79: 12}
    selected = (11, 19, 53, 79)
    height_limit = 511705088 * 1024
    low_level, high_level = 12, 28
    assert min(levels[s] for s in selected) == low_level
    for p, weight in weights.items():
        assert p > 2 and all(p % d for d in range(2, isqrt(p) + 1))
        assert 2**weight <= p**1024
        assert weight * 2**high_level > height_limit

    # Reduce the exponent by a checked period of each base. For the
    # nonunits the square already vanishes modulo the prime square.
    totals = {}
    once = {}
    for p, modulus, period in [(2, 8, 4), *((p, p*p, p*(p-1)) for p in weights)]:
        count = 0
        divisible_once = 0
        for s in selected:
            unit = gcd(s, modulus) == 1
            if unit:
                assert pow(s, period, modulus) == 1
            else:
                assert pow(s, 2, modulus) == 0
            for t in range(low_level, high_level):
                power = pow(s, pow(2, t, period), modulus) if unit else 0
                shift = (power + 3) % modulus
                assert shift != 0, (s, t, modulus)
                divisible_once += (shift % p == 0 and p != 2)
                count += 1
        totals[modulus] = count
        if p != 2:
            once[p] = divisible_once
    assert totals == {8: 64, 121: 64, 289: 64, 361: 64, 2809: 64, 6241: 64}
    assert once == {11: 0, 17: 0, 19: 6, 53: 0, 79: 1}
    print('Dyadic levels checked:', low_level, 'through', high_level - 1)
    print('Nonzero shift cases by modulus:', totals)
    print('Shift cases divisible by p but not p²:', once)

    # The empty-selection index-60 budget contributes 60 - 5 ordinary
    # primes. The five bases and the prime 2 add at most six factors.
    small_factor_cap = (60 - len(weights)) + len(weights) + 1
    reserve_exponent = 107
    upper_exponent = small_factor_cap * reserve_exponent
    lower_exponent = 3 * 2**low_level - 1
    smallest_child_product = (min(selected)**(2**low_level) + 3) // 2
    assert min(selected) > 2**3
    assert upper_exponent == 6527 and lower_exponent == 12287
    assert 2**upper_exponent < 2**lower_exponent < smallest_child_product
    print('All-small upper exponent:', upper_exponent)
    print('Single-root strict lower exponent:', lower_exponent)

    available = 18 + 17
    required = len(selected)
    assert 2*15 + required <= available < 2*16 + required
    print('Counting inequality permits B at most', (available - required) // 2)


if __name__ == '__main__':
    main()
