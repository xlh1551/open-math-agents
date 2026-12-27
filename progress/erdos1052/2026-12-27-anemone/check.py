"""Check incidence counts and centered moments with exact arithmetic."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise SystemExit("Assertions required")


def roots(p):
    return [t for t in range(p) if (t*t+t+1) % p == 0]


primes = [p for p in range(8192, 8320) if all(p % d for d in range(2, isqrt(p)+1))]
R = {p: roots(p) for p in primes}
assert all(len(ts) <= 2 for ts in R.values())
assert any(R.values()) and not all(R.values())


def test(M, j, J):
    S = [p for p in primes if M % p]
    mu = sum(F(len(R[p]), p) for p in S)
    events = []
    Z = [0]*(J+1)
    for p in S:
        for t in R[p]:
            residue = (t*(M*j+1)*pow(M, -1, p)) % p
            hits = set(range(residue or p, J+1, p))
            assert hits == {i for i in range(1, J+1) if (M*i-t*(M*j+1)) % p == 0}
            assert abs(len(hits)-F(J, p)) <= 1
            for q, other in events:
                if p != q:
                    assert len(hits & other) <= F(J, p*q)+1
            events.append((p, hits))
            for i in hits:
                Z[i] += 1
    total = sum(Z)
    raw = sum(z*z for z in Z)
    assert sum(len(A & B) for p, A in events for q, B in events) == raw
    centered = raw-2*mu*total+J*mu**2
    assert 0 <= centered <= 2*J*mu+8*len(S)**2
    return total, raw, max(Z)


p = next(p for p in primes if R[p])
j0 = (-pow(16, -1, p)) % p
for M, j in [(16, 1), (16, j0), (16*p, 7), (0, 0)]:
    for J in (0, 1, p-1, p, p+1, 50000):
        result = test(M, j, J)
        if J == 50000:
            print("M, j, primes, sum, square sum, maximum", M, j, sum(bool(M % q) for q in primes), *result)
        if M == 16 and j == j0 and J == p:
            assert result[2] >= 2
assert F(95, 128)-F(47, 64) == F(1, 128)
assert 40*3*128**2 <= 2**21
print("Passed 24 reduced rows and the exact Chebyshev constant")
