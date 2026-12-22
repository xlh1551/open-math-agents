"""Independent, finite checks for the elementary counts and endpoint arithmetic."""
from math import comb
from itertools import accumulate

if not __debug__:
    raise SystemExit("Checks require Python assertions")

def prefixes(items):
    return list(accumulate(items))

def large_primes(n):
    flags = [False, False] + [True] * (n - 1)
    for candidate in range(2, n + 1):
        if flags[candidate]:
            yield candidate
            for k in range(2 * candidate, n + 1, candidate):
                flags[k] = False

limit = 100000
primes = list(large_primes(limit))
for m in range(1, 513):
    middle = comb(m, m // 2)
    assert middle <= 2 ** (2 * (m // 2))
    assert all(middle % p == 0 for p in primes if (m + 1) // 2 < p <= m)
print("Central binomial checks", 512)

checks = 0
for b in range(1, 11):
    cutoff = 2 ** b
    size = min(limit, cutoff ** 5)
    clean = [False] + [True] * size
    above = [0] * (size + 1)
    for p in primes:
        if p > size:
            break
        if p <= cutoff:
            for k in range(p, size + 1, p):
                clean[k] = False
        else:
            above[p] = 1
    prime_count = prefixes(above)
    divisors = [0] * (size + 1)
    for z in range(1, size + 1):
        if clean[z]:
            for k in range(z, size + 1, z):
                divisors[k] += 1
    total = prefixes(divisors)
    rough = prefixes(clean)
    for n in range(1, size + 1):
        j = next(i for i in range(1, 6) if n <= cutoff ** i)
        assert divisors[n] <= 2 ** (j - 1)
        assert b * prime_count[n] <= 2 * n
        assert b * (rough[n] - 1) <= 2 * total[n] <= 32 * n
    assert total[size] == sum(size // z for z in range(1, size + 1) if clean[z])
    checks += size
print("Rough divisor and prime prefix checks", checks)

for t in range(160, 10001):
    b = t // 5 + 1
    assert 4 * b < t < 5 * b
    assert 128 * b * t ** 2 <= 2 ** (t - 4 * b)
    assert 1 + 32 * t <= 160 * b
print("Logarithmic cutoff checks", 10001 - 160)
