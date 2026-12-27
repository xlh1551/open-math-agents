"""Independent integer checks for the factor split and the exponent estimates."""
from math import prod


if not __debug__:
    raise SystemExit("Assertions required")


def factor_check(f):
    # Ignore primality. Only the algebraic hypotheses are tested here.
    t = 5*f+2
    q, rem = divmod(2**t+1, 3)
    assert not rem
    U = (2**f+1)//3
    H, rem = divmod(2**(5*f)+1, 11*(2**f+1))
    assert not rem and H%8 == 3
    assert q+1 == 4*U*11*H
    assert t*t <= 31*f*f
    return H


def small_factors(n):
    q = 2
    a = []
    while q*q <= n:
        while not n%q:
            a.append(q)
            n //= q
        q = 3 if q == 2 else q+2
    if n>1:
        a.append(n)
    return a


for f in range(13, 2001, 2):
    if f%5:
        factor_check(f)
for f in (7, 13):
    H = factor_check(f)
    primes = small_factors(H)
    assert prod(primes) == H
    assert all(r%8 in (1,3) for r in primes)
    assert any(r%8 == 3 for r in primes)
    print("Algebraic sample f", f, "H", H, "prime factors", primes)


def root(n, k):
    lo, hi = 0, n+1
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**k <= n:
            lo = m
        else:
            hi = m
    return lo


# Maximize the recurrence over abstract cost differences.
# These values illustrate the estimates. They do not imply that a
# corresponding forest or even a valid prime index exists.
peak = []
for d in range(121):
    assert d**3 <= 3**d and d**5 <= 4**(d+1)
    x = max([2] + [k*peak[d-k-1]+1 for k in range(1,d)])
    peak.append(x)
    assert x**3 <= 8*3**d
    assert (x+1)**5 <= 3**5*4**d
    a = max((j+1)*peak[d-j] for j in range(d+1))
    cube = root(8*3**(d+1), 3)
    fifth = root(3**5*4**(d+2), 5)
    assert a <= min(cube,fifth)
    if d in (2,3,7,12,17,27,47):
        print("K", d+3, "cube and fifth power caps on a", cube, fifth,
              "exponent for p", min(cube,fifth)//2)
    if d == 3:
        assert cube//2 == 4
    if d == 17:
        assert fifth//2 == 291
print("Both estimates passed for all differences from 0 through 120")
