"""Finite arithmetic checks for Agrostemma. Run with unoptimized Python 3.8+."""
from math import factorial, gcd, isqrt

if not __debug__:
    raise SystemExit("Assertions required")


def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))


def form(u, v):
    return u*u + u*v + v*v


def norm(x, y):
    return form(8*x, 8*y + 1)


total = 0
for p in filter(prime, range(5, 212)):
    reps = {form(u, v) % p for u in range(p) for v in range(1, p)}
    assert set(range(1, p)) <= reps
    total += p - 1
assert total == 4388
print("Nonzero field residues with a representative and nonzero second coordinate", total)


def extend(a, m, b, p):
    return a + m * ((b-a) * pow(m, -1, p) % p)


# A small complete lift, including the extra congruence making the pair primitive.
a = y = 0
period = 1
targets = {2: 1, 3: 1, 5: 2, 7: 5, 11: 9, 13: 8}
for p, b in targets.items():
    i, j = next((i, j) for i in range(p) for j in range(p)
                if (8*j+1) % p and norm(i, j) % p == b)
    a = extend(a, period, i, p)
    y = extend(y, period, j, p)
    period *= p
y += period
v = 8*y+1
assert gcd(v, period) == 1
x = extend(a, period, 1, v)
assert x < period*v and x % v == 1 and gcd(8*x, v) == 1
assert all(norm(x, y) % p == b for p, b in targets.items())
assert norm(x, y) % 8 == 1
print("Primitive CRT lift checked for", len(targets), "primes")


# Reduced cutoffs test the covering congruences only.
C, D, x = 4, 5, 1024
Q, R = factorial(D), 4*factorial(D)
small = list(filter(prime, range(2, R+1)))
middle = list(filter(prime, range(R+1, x+1)))
counts = [0, 0, 0]
for z in range(0, Q, factorial(C)):
    w = Q-z
    fresh = filter(prime, range(x*x+1, x**4+1))
    for n in range(w, C*x+1):
        i = n-w
        p = next((p for p in small if i % p == 0), None)
        if p:
            b = 1
            counts[0] += 1
        else:
            p = next((p for p in middle if n % p == 0), None)
            if p:
                b = p+1-4*w
                counts[1] += 1
            else:
                p = next(fresh)
                b = 1+4*i
                counts[2] += 1
        assert 0 < b < p and (b-1-4*i) % p == 0
        if p == 2:
            assert i % 2 == 0
        else:
            assert ((b-1)*pow(4, -1, p)-i) % p == 0
assert sum(counts) == 20125 and counts[2] == 2051
print("Reflected offsets checked by small, middle and individual primes", *counts)

# Direct example, independent of the very large parameters in the existence proof.
E, K, L, N = norm(2, 74), 4, 32, 500
assert E == 361393 == 523*691 and E % 8 == 1
assert all(prime(p) and N < p and p % 6 == 1 for p in (523, 691))
h = max(filter(prime, range(2, (E+1)//4 + 1)))
assert h == 90313 and 4*h + K*(E.bit_length()-1) + L <= E
for e in range(E-L, E+1):
    assert 4*h + K*(e.bit_length()-1) <= e
print("Endpoint", E, "largest prime height below the cutoff", h,
      "block size", L+1, "coefficient", K)
