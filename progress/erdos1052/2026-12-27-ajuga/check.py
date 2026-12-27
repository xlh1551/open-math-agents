"""Independent finite checks of the spacing, endpoint and counting arguments."""
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Assertions required")


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def factors(n):
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n


# A small progression found directly. Check the endpoint assertions by trial
# division without using the factorial sieve or its large growth hypotheses.
P, X, Y = 105, 17, 1
L, N, K = 8, 7, 1
V = 8*Y+1
base = (8*X)**2 + 8*X*V + V*V
seen = set()
endpoints = []
for i in range(1, 17):
    U = 8*(X + P*V*i)
    E = U*U + U*V + V*V
    assert gcd(U, V) == 1 and gcd(E, P) == 1
    assert E % 8 == 1 and (E-base) % P == 0
    assert all(p > N and p % 6 == 1 for p in factors(E))
    assert not endpoints or endpoints[-1]+L < E
    h = (E+1)//4
    while not prime(h):
        h -= 1
    assert 4*h + K*(E.bit_length()-1) + L <= E
    for e in range(E-L, E+1):
        assert e not in seen and 4*h + K*(e.bit_length()-1) <= e
        seen.add(e)
    endpoints.append(E)
assert len(seen) == 144 and endpoints[0] == 59297761 and endpoints[-1] == 14665331161
print("Directly checked", len(endpoints), "separated endpoints from", endpoints[0],
      "to", endpoints[-1], "covering", len(seen), "positions")

# Check selection of the power of four and exponent inequalities at the
# boundaries and interior of many log windows. Use exponents for large powers.
cases = 0
for m in range(1, 81):
    d = 64*(m+1)
    for t in (2, 3, 8, 24, 128*(m+1), 256*(m+1)):
        x = 4**t
        for s in (d*x, d*x+1, 2*d*x-1, 3*d*x, 4*d*x-2, 4*d*x-1):
            assert ((s//d).bit_length()-1)//2 == t
            a = s//2 - 24*x
            assert 2*a+40*x+20 <= s and m*(s+1) <= 2*a*(m+1)
            for k in (0, 1, 100):
                C = 4*d*k + 3
                assert x + 4*x + k*s <= 4*C*x
            if m <= 4 and t <= 3:
                H = (1 << (s+1))-1
                J = 1 << a
                assert H**m <= J**(2*(m+1)) and (1 << (2*a+40*x+20)) <= H
            cases += 1
assert cases == 2880
print("Scale, size, count and saving inequalities checked in", cases, "cases")
