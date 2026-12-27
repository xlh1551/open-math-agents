"""Independent checks of the local restrictions and Euler factors."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise SystemExit("Assertions required")


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def divisors(n):
    return {a for d in range(1, isqrt(n)+1) if n % d == 0 for a in (d, n//d)}


# Check the support-dependent arithmetic separately. These tests do
# not assert that a number satisfying FiveNoFive.Data exists.
for a in range(5, 60000, 6):
    assert pow(2, a, 9) == 5
    for p in (11, 17, 41, 53):
        if pow(2, a, p) == p-1:
            assert p == 11 and a % 5 == 0
assert prime(251) and pow(2, 25, 251) == 250
print("Modulo-nine and repeated-support tests", 10000)

# For b=e-2, simulate the necessary restrictions on all divisors.
# The second test is the obstruction from 251.
passed = rejected = 0
for e in range(19, 50001, 6):
    if not prime(e):
        continue
    b = e-2
    if b % 25 == 0 or any(a % 6 == 5 and a % 5 for a in divisors(b)):
        rejected += 1
        continue
    f, rem = divmod(b, 5)
    assert rem == 0 and all(d % 6 == 1 for d in divisors(f))
    assert all(d <= 5 or not prime(d) or d % 3 != 2 for d in divisors(b))
    passed += 1
assert passed and rejected
print("Prime exponents in the reduced residue test, passing and rejected", passed, rejected)

# Direct enumeration of t without using a finite field generator.
primes = [p for p in range(8192, 10001) if prime(p)]
left = right = F(1)
split = 0
for p in primes:
    q = sum((t*t+t+1) % p == 0 for t in range(p))
    assert q == (2 if p % 3 == 1 else 0)
    split += q == 2
    a = 2 if p % 3 == 2 else 1
    rate = F(a, p-a)
    assert 0 <= rate <= F(3, p)
    x, y = (1+F(1, p))**4, (1+F(q, p))*(1+rate)**2
    assert x <= y
    left *= x
    right *= y
assert left <= right and 20**4 >= 4096*31
print("Prime factors tested, with two roots, with no roots", len(primes), split, len(primes)-split)
