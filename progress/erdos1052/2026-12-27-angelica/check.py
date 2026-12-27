"""Reduced arithmetic test of the filters, representation code and height boundary."""
from collections import defaultdict
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Assertions required")

# Fourth-power conversion, including every remainder of 3T modulo 4.
for r in range(1, 100001):
    T = r.bit_length()-1
    assert (2**(3*T//4))**4 <= r**3
assert 4*(95*(2**21)//128+65) <= 3*2**21
assert 66*2 > 131
print("Fourth-power checks", r)

# The actual asymptotic scales are far larger. Use a reduced prime range
# and a fixed hit cutoff to exercise the filters, including collisions.
R, J, L, D, A = 1, 225, 3, 15, 8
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
roots = {p: [t for t in range(p) if (t*t+t+1) % p == 0]
         for p in primes if p <= 257 and M % p}
fibers = defaultdict(list)
examined = removed = many = 0
for i in range(D+1, J):
    for j in range(1, J):
        a, b = M*i, M*j+1
        if gcd(a, b) != 1:
            continue
        e = norm(i, j)
        if e % 3 == 0:
            continue
        examined += 1
        if any(prime((e-16*u-13)//4) for u in kept):
            removed += 1
            continue
        factors = set(divisors(e))
        score = sum((a-t*b) % p == 0 for p in roots for t in roots[p])
        assert score == len(factors.intersection(roots))
        if score > 1:
            many += 1
            continue
        fibers[e].append((a, b))

collisions = checks = 0
for e, pairs in sorted(fibers.items()):
    factors = set(divisors(e))
    assert e % M == 1 and e <= H
    assert all(p > 3 and p % 6 == 1 for p in factors)
    assert 258**len(factors.difference(roots)) <= e
    x, y = pairs[0]
    codes = {frozenset(p for p in factors if (a*y-x*b) % p == 0) for a, b in pairs}
    assert len(codes) == len(pairs) <= 2**len(factors)
    collisions += len(pairs) > 1
    for k in range(e-L, e+1):
        t = k.bit_length()-1
        for h in range((k+1)//4, (32*k-33*t)//128, -1):
            if h % 4 == 1:
                assert not prime(h)
                checks += 1
ordered = sorted(fibers)
assert all(a+L < b for a, b in zip(ordered, ordered[1:]))
survivors = sum(map(len, fibers.values()))
assert survivors == examined - removed - many
assert removed and many and collisions and checks
print("Primitive pairs prime to 3 in norm, shifted-prime exclusions, high scores", examined, removed, many)
print("Survivors, norms, norms with multiple representations", survivors, len(fibers), collisions)
print("Near-height composite checks across the blocks", checks)
