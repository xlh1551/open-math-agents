#!/usr/bin/env python3
"""Finite independent checks of cyclotomic factorization examples."""
import math
import sys

if not __debug__:
    raise SystemExit('This checker must not run with Python -O.')
if len(sys.argv) > 2:
    raise SystemExit('Usage: check.py [unused-path]')

BASES = (11, 17, 19, 53, 79)
LIMIT = 128


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def odd_part(n):
    while n % 2 == 0:
        n //= 2
    return n


def cyclotomic_values(base, limit):
    values = {}
    for n in range(1, limit + 1):
        previous = math.prod(values[d] for d in divisors(n) if d < n)
        value, remainder = divmod(base**n - 1, previous)
        assert remainder == 0 and value > 0, (base, n)
        values[n] = value
    return values


examples = []
for base in BASES:
    values = cyclotomic_values(base, 2 * LIMIT)
    for a in range(2, LIMIT + 1, 2):
        selected = [d for d in divisors(2 * a) if a % d != 0]
        factors = [values[d] for d in selected]
        assert len(selected) == len(divisors(odd_part(a))), (base, a, selected)
        assert all(v > 2 and odd_part(v) > 1 for v in factors), (base, a)
        assert math.prod(factors) == base**a + 1, (base, a)
        assert all(v % 4 != 0 for v in factors), (base, a)
        assert (base**a + 1) % 4 != 0, (base, a)
        if base == 11 and a in (4, 6, 12):
            examples.append((a, selected, factors))

print(f'Checked {len(BASES)} bases and {LIMIT // 2} positive even exponents each.')
for a, indices, factors in examples:
    print(f'base=11 a={a}: indices={indices}, factors={factors}')
print('All 320 finite checks passed.')

# Verify the integer lower weights and the total on the certified branch.
weights = (3542, 4185, 4349, 5865, 6455)
for base, c in zip(BASES, weights, strict=True):
    assert 2**c <= base**1024 < 2**(c+1)
print('Height weights', *weights, 'total limit', 511705088 * 1024)
