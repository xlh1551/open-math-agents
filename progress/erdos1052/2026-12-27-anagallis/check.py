"""Exhaustive reduced checks of the encoding, root counts and weighted sums."""
from fractions import Fraction as F
from math import prod
from collections import Counter
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Assertions required")


def short_pair(d, t):
    seen = {}
    for x in range(isqrt(d)+1):
        for y in range(isqrt(d)+1):
            key = (x-t*y) % d
            if key in seen:
                u, v = seen[key]
                return x-u, y-v
            seen[key] = x, y
    raise AssertionError((d, t))


def encode(d, t):
    a, c = short_pair(d, t)
    assert abs(a) <= isqrt(d) and abs(c) <= isqrt(d) and (a or c)
    assert (a-t*c) % d == 0
    q = a*a+a*c+c*c
    k, rem = divmod(q, d)
    assert 2*q == (a+c)**2+a*a+c*c
    assert rem == 0 and k in (1, 2, 3)
    assert gcd(c, d) == 1
    return a, c


limit = 10000
squarefree = [True]*(limit+1)
for p in range(2, isqrt(limit)+1):
    for m in range(p*p, limit+1, p*p):
        squarefree[m] = False
hist = Counter()
codes = set()
mass = F(0)
roots = [0]*(limit+1)
support = [[] for _ in roots]
for p in range(2, limit+1):
    if not support[p]:
        for m in range(p, limit+1, p):
            support[m].append(p)
levels = products = 0
for d in range(1, limit+1):
    if squarefree[d] and gcd(d, 6) == 1:
        for t in range(d):
            if (t*t+t+1) % d:
                continue
            code = encode(d, t)
            assert code not in codes
            codes.add(code)
            a, c = code
            hist[(a*a+a*c+c*c)//d] += 1
            roots[d] += 1
        assert roots[d] == prod(roots[p] for p in support[d])
        if len(support[d]) == 1:
            assert roots[d] <= 2
        products += 1
        mass += F(roots[d], d)
    assert len(codes) <= (2*isqrt(d)+1)**2 <= 9*d
    if d & (d-1) == 0:
        s = d.bit_length()-1
        assert mass <= 9*(1+2*s)
        levels += 1
    if d in [1, 100, 1000, 4000, limit]:
        print("N, roots, code multipliers:", d, len(codes), sorted(hist.items()))
print("Admissible moduli and dyadic checks:", products, levels)
