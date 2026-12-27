"""Exact finite checks for the mass estimate and the choice of exponents."""
from fractions import Fraction as F
from math import gcd, prod


def factors(n):
    p, result = 2, {}
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0)+1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


limit = 1024
facts = [factors(b) for b in range(1, limit+1)]
primes = [b for b, ps in enumerate(facts, 1) if ps == {b: 1}]
terms = [prod((F(p-3, p*p) for p in ps), start=F(1))
         if all(e == 1 for e in ps.values()) else F(0) for ps in facts]
tests = 0
for b in (5, 7, 11, 16, 32, 64, 128):
    small = {p for p in primes if p <= b}
    for delta in [1] + list(range(13, 142, 16)):
        support = small | factors(delta).keys()
        z = prod(support)
        rho = prod(F(p-1, p) for p in support)
        free = g = h = F(0)
        family = set()
        for d in range(1, limit+1):
            h += F(1, d)
            if gcd(d, z) == 1:
                free += F(1, d)
                if terms[d-1]:
                    a = frozenset(facts[d-1])
                    assert prod(a) == d and a not in family
                    family.add(a)
                    g += terms[d-1]
            assert h*rho <= free
            assert (1-F(4, b))*free <= g and g >= 1
            assert len(family) <= d
            tests += 1
print("Harmonic and retained mass comparisons:", tests)

h = F(0)
for i in range(1, 4097):
    h += F(1, i)
    if i & (i-1) == 0:
        assert 3*h >= 2*(i.bit_length()-1)
for r in range(121):
    d = 2**(31*r)
    for n in (2**(64*r), 2**(64*r)+1, 7*2**(64*r)):
        assert d*d <= n and d*d*3*n*2**r*2**r <= 3*n*n
        assert (1-F(4, 2**64))*F(2*31*r, 3) >= 20*r
print("Dyadic levels: 13. Scale and error checks:", 121*3)
