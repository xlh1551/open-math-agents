"""Check the finite arithmetic used by Anthemis53.

The optional ember-next path preserves the common release interface.
The calculations are self-contained.
"""
from math import isqrt, prod
import sys


def main():
    if not __debug__ or len(sys.argv) > 2:
        raise SystemExit("Usage: python3 -B check.py [ember-next] (assertions enabled)")

    levels = {11: 12, 17: 9, 19: 13, 53: 18, 79: 12}
    weights = {11: 3542, 17: 4185, 19: 4349, 53: 5865, 79: 6455}
    assert all(s > 2 and all(s % d for d in range(2, isqrt(s) + 1)) for s in levels)

    support_product = prod(levels)
    assert support_product == 14876411 < 2**24
    ordinary_budget, high_budget, root_count = 60 - len(levels), 22, 14
    ordinary_children = ordinary_budget - root_count
    high_children = high_budget - root_count
    assert (ordinary_children, high_children) == (41, 8)
    assert (1 + 1) % 4 == 2 and 3072 % 4 == 0
    shift_exponent = ordinary_children * 24 + high_children * 107 + 1 + 6 * 24
    assert shift_exponent == 1985
    assert 2 * (2**shift_exponent - 1) < 2**2048
    print("Support product:", support_product)
    print("Ordinary and high child bounds:", ordinary_children, high_children)
    print("Shift upper exponent:", shift_exponent)

    # The cyclotomic lower bound is strict beyond each displayed power.
    lower_exponents = {
        s: ((s - 1)**(2**min(11, level))).bit_length() - 1
        for s, level in levels.items()
    }
    assert min(lower_exponents.values()) == 2048
    print("Single-root factor lower exponents by base:", lower_exponents)

    height_limit = 511705088 * 1024
    dyadic_cutoff, odd_cutoff = 28, 2**18
    assert all((s**1024).bit_length() - 1 == weights[s] for s in levels)
    assert all(weights[s] * 2**dyadic_cutoff > height_limit for s in levels)
    assert all(weights[s] * 2**level * odd_cutoff > height_limit
               for s, level in levels.items())
    print("Height limit and strict dyadic and odd cutoffs:",
          height_limit, dyadic_cutoff, odd_cutoff)

    # Successive squaring gives s^(2^t) even when s is a nonunit.
    modulus = 8 * support_product**2
    moduli = [8, *(p**2 for p in levels)]
    totals = dict.fromkeys(moduli, 0)
    once = dict.fromkeys(levels, 0)
    by_base = {}
    for s, level in levels.items():
        power = s
        for t in range(dyadic_cutoff):
            if t >= level:
                shift = power + 3
                assert all(shift % m != 0 for m in moduli), (s, t)
                assert shift % 8 == 4
                for m in moduli:
                    totals[m] += 1
                for p in levels:
                    once[p] += shift % p == 0
            power = power * power % modulus
        by_base[s] = dyadic_cutoff - level
    assert by_base == {11: 16, 17: 19, 19: 15, 53: 10, 79: 16}
    assert all(total == 76 for total in totals.values())
    assert once == {11: 0, 17: 0, 19: 8, 53: 0, 79: 1}
    print("Dyadic levels checked by base:", by_base)
    print("Nonzero shift cases by modulus:", totals)
    print("Shift cases with support valuation one:", once)

    available = 18 + 17
    required = len(levels)
    assert 2 * 15 + required <= available < 2 * 16 + required
    print("Counting inequality permits B at most", (available - required) // 2)


if __name__ == "__main__":
    main()
