"""Independent arithmetic checks and a small model of the endpoint filter."""
from math import gcd, isqrt

# Extreme values in the linear inequalities used to detect a forbidden shift.
for r in range(1, 5001):
    d, t, length = 31*r+1, 131*r, r//2
    e = 256*d + 1
    assert 32*e >= 13*33*t+32*length+5120
    assert 128*d+33*t+32*length <= 32*e
    assert 32*(16*(17*r//2)+13) >= 33*t+32*length

# Combined losses and the target, multiplied by 2400 for integer arithmetic.
assert 120 < 2400 - 24 - 24 - 24 - 2121
print("Boundary cases:", r)

# A reduced example for the filtering argument only. It does not meet
# the asymptotic theorem's size assumptions. Enumerate all nearby primes
# independently of the retained residue classes to check the implication.
R, J, L, D, A = 15, 72, 3, 15, 8
M = 16*R
H = 3*(M*J+1)**2
limit = isqrt(H)
sieve = bytearray([1])*(limit+1)
for i in range(2, isqrt(limit)+1):
    if sieve[i]:
        for j in range(i*i, limit+1, i):
            sieve[j] = 0
primes = [i for i in range(2, limit+1) if sieve[i]]


def divisors(n):
    assert 1 < n <= H
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
    if n > 1:
        yield n


def prime(n):
    return n >= 2 and next(divisors(n)) == n


def norm(i, j):
    x, y = M*i, M*j+1
    return x*x+x*y+y*y


kept = [u for u in range(A) if gcd(R, 4*u+3) == 1]
values = set()
pairs = removed = 0
for i in range(D+1, J):
    for j in range(1, J):
        if gcd(M*i, M*j+1) != 1:
            continue
        e = norm(i, j)
        assert e % M == 1
        bad = False
        for u in kept:
            h, rem = divmod(e-(16*u+13), 4)
            assert rem == 0
            bad |= h>D and prime(h)
        if bad:
            removed += 1
            continue
        pairs += 1
        values.add(e)

checks = 0
for e in sorted(values):
    assert e <= H and e % 16 == 1
    assert all(e % (4*p) == 1 for p in (2, 3, 5))
    assert all(p>5 and p % 6 == 1 for p in divisors(e))
    for k in range(e-L, e+1):
        t = k.bit_length()-1
        for h in range((k+1)//4, (32*k-33*t)//128, -1):
            if h % 4 == 1:
                assert not prime(h)
                checks += 1
ordered = sorted(values)
assert all(a+L < b for a, b in zip(ordered, ordered[1:]))
assert removed and checks and values
print("Reduced grid, retained indices:", J, kept)
print("Removed pairs, survivors, distinct norms:", removed, pairs, len(values))
print("Near-height composite checks across the blocks:", checks)
