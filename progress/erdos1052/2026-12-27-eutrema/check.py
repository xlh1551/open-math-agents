"""Exact arithmetic for the cutoff and synthetic tests of the ten-prime cut."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod, isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled")
root = Path(__file__).resolve().parent
assert "1 - (1/2^21 + 9/2^40)" in (root / "EutremaReserve.lean").read_text()
assert "l^21 * (eutTail * cinPair true * (r*z))" in (root / "EutremaComplete.lean").read_text()
T = 1 - Q(1, 2**21) - Q(9, 2**40)
assert T == Q(2**40 - 2**19 - 9, 2**40)
assert Q(2**21, 2**21+1) * Q(2**40, 2**40+1)**9 >= T > 0
assert (31+1)*(61+1) % 64 == 0
assert 5 + 10 + 6 == 21
assert T * Q(31*61, 32*62) > 0

def primes(cut, count):
    a = []
    q = cut + (1-cut) % 6
    while len(a) < count:
        if (q+1)%31 and (q+1)%61 and all(q % d for d in range(5, isqrt(q)+1, 2)):
            a.append(q)
        q += 6
    return a

def ratio(rows):
    return prod(Q(q, q+1) for q in rows)

def val(x):
    return (x & -x).bit_length() - 1

small = [7,13,31,37,43,61,67,73,103,127,157,211,313,421,823]
high = primes(2**40, 12)
middle = primes(2**21, 4)
tests = 0
for n in range(9, 13):
    for big in combinations(high, n):
        for j in range(1, 5):
            data = small + middle[:j] + list(big)
            removed = data[-10:]
            W = [q for q in data[:-10] if q not in (31, 61)]
            assert removed[0] > 2**21 and removed[1] > 2**40
            assert all((q+1)%p for p in removed + [31, 61] for q in W)
            assert ratio(removed) >= T
            assert ratio(data) >= T * Q(31*61,32*62) * ratio(W)
            v = sum(val(q+1) for q in W)
            m = 5 + sum(val(q+1) for q in data)
            assert v + 21 <= m
            for l in (Q(1),Q(160001,160000),Q(7,6)):
                assert l**(v+21) * T * Q(31*61,32*62) * ratio(W) <= l**m * ratio(data)
            tests += 1
print('cutoff', T, 'reserve', 21, 'synthetic tests', tests)
