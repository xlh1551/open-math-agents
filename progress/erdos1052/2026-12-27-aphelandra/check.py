"""Independent arithmetic checks of the start, descent step and final factors."""
from math import gcd, isqrt, prod

if not __debug__:
    raise SystemExit("Assertions required")


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def factors(n):
    result = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            result.append(d)
            n //= d
        d += 1 if d == 2 else 2
    return result + ([n] if n > 1 else [])


# Independent trial division in place of the Lean Lucas certificate.
c = 4363953127297
assert prime(c) and (2**49+1) % c == 0
assert prime(829) and (c+1) % 829 == 0 and (829+1) % 5 == 0
assert prime(251) and (2**25+1) % 251 == 0
assert prime(281) and (2**35+1) % 281 == 0
print("Start and shifted exclusions checked")

# Test the arithmetic implications for reduced f, without assuming
# primality of the parent quotient or existence of Data.
steps = 0
for f in range(3, 5001):
    if any(p % 6 != 1 or p == 7 for p in factors(f)):
        continue
    t = 5*f+2
    F = 2**f+1
    q = (2**t+1)//3
    assert 2**t+1 == 3*q and 3*(q+1) == 4*(2**(5*f)+1)
    assert F % 9 == 3 and (q+1) % (F//3) == 0
    assert gcd(F, 11*17*19*41*53*79) == 1
    for p in set(factors(f)):
        assert 13 <= p and 5*p+2 <= t
        assert F % (2**p+1) == 0
    steps += 1
assert steps
print("Reduced shift tests", steps)

# Check prime quotients as well as composite ones. These are examples
# for the final arithmetic only. No support condition is inferred.
composites = 0
for t in range(13, 44, 6):
    if not prime(t):
        continue
    Q, rem = divmod(2**t+1, 3)
    assert rem == 0 and Q % 8 == 3
    ps = factors(Q)
    assert prod(ps) == Q and len(ps) == len(set(ps)) and 3 not in ps
    for r in ps:
        assert prime(r) and r > 2*t
        assert pow(-2, t, r) == 1 and (-2) % r != 1
        assert r % 8 in {1, 3}
    assert any(r % 8 == 3 for r in ps)
    if t == 37:
        assert ps == [1777, 25781083]
        assert all((p+1) % z for p in ps for z in (11, 17, 41, 53))
    composites += len(ps) > 1
    print("Index and quotient factors", t, ps)
assert composites
