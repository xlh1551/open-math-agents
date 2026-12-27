"""Finite tests of prime costs, subset moments and the rational growth constants."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

if not __debug__:
    raise SystemExit("Assertions required")


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def rate(p):
    return F(sum((t*t+t+1) % p == 0 for t in range(p)), p)


def check_moment(weights):
    total = moment = light = 0
    cost = sum(w*p.bit_length() for p, w in weights.items())
    b = max(1, -(-cost // 1))
    for k in range(len(weights)+1):
        for A in combinations(weights, k):
            w = prod(weights[p] for p in A)
            c = sum(p.bit_length() for p in A)
            total += w
            moment += w*c
            if c <= 2*b:
                light += w
    assert total == prod(1+w for w in weights.values())
    assert moment <= total*cost and total <= 2*light
    print("Primes, subsets, cost ceiling, tail present", len(weights), 2**len(weights), b, light < total)


values = {p: rate(p) for p in range(256, 4097) if prime(p)}
for r in range(1, 7):
    S = [p for p in values if p <= 4**r]
    assert sum(values[p]*p.bit_length() for p in S) <= 32*r
    assert prod(1+values[p] for p in S) <= 4096*r
    print("r, prime count", r, len(S))
check_moment({})
check_moment(dict([(p, w) for p, w in values.items() if w][:12]))
large = {p: rate(p) for p in range(8192, 8500) if prime(p)}
assert all(w <= F(1, 4096) for w in large.values())
check_moment(dict([(p, w) for p, w in large.items() if w][:12]))
assert F(33, 32)**23 >= 2
assert F(129, 4096)*23*(1024+13) < F(47, 64)*1024
print("Large prime tests and exact group constants passed", len(large))
