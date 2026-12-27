"""Test the squarefree rank argument and the cost of the descent independently."""
from itertools import product
from math import prod

if not __debug__:
    raise SystemExit("Assertions required")


def factors(n):
    out = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            out.append(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out.append(n)
    return out


support = {}
pairs = nonsquarefree = 0
for a in range(1, 54, 2):
    fa = 2**a + 1
    primes = factors(fa)
    assert prod(primes) == fa and 3 in primes
    if len(set(primes)) < len(primes):
        nonsquarefree += 1
        continue
    support[a] = set(primes) - {3}
    if a > 1:
        P = max(factors(a))
        assert a <= P**len(support[a])
        for b in range(1, a, 2):
            if a % b == 0:
                assert (2**a+1) % (2**b+1) == 0
                assert support[b] < support[a]
                pairs += 1
assert pairs and nonsquarefree
print("Squarefree odd seeds, excluded, strict support pairs",
      len(support), nonsquarefree, pairs)

# Track exponents directly. In reverse order each parent maps x to
# 1+c*x, where c is its child count. The initial root count multiplies
# the result. Allow all positive child counts here.
tests = sharp = 0
for length in range(6):
    for children in product(range(1, 7), repeat=length):
        exp = 1
        for c in reversed(children):
            exp = 1+c*exp
        for roots in range(1, 16):
            L = roots + sum(children)
            assert roots*exp <= 2**(L-1)
            sharp += roots*exp == 2**(L-1)
            tests += 1
assert sharp and tests
print("Root and child-count sequences, equalities", tests, sharp)

# Test the largest-prime step in isolation for the qualifying factorizations.
steps = 0
for f in range(3, 10001):
    ff = factors(f)
    if not all(a >= 13 and a % 6 == 1 for a in ff):
        continue
    a = max(ff)
    t = 5*f+2
    assert a < t and t <= 13*f and f <= a**len(ff)
    steps += 1
assert steps
print("Largest-prime steps", steps)
