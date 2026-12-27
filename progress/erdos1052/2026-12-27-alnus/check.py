"""Independent finite examples for the shifted norm sieve. No third-party packages."""
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod


def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))


def box(n):
    return product(range(n), repeat=2)


def norm(m, z):
    x, y = m*z[0], m*z[1]+1
    return x*x + x*y + y*y


def density(p):
    return F(p-3, p*p)


def hits(p, m, d):
    # Direct enumeration, independent of the Lean line parametrization.
    pairs = [z for z in box(p) if (norm(m, z)-d) % p == 0]
    assert len(pairs) >= p-3
    return set(pairs[:p-3])


def mass(a):
    return prod(map(density, a), start=F(1))


count = 0
for p in range(5, 43):
    if not prime(p):
        continue
    for m, d in product(range(1, p), repeat=2):
        hits(p, m, d)
        count += 1
print("Conics checked:", count)

m, d = 16, 13
primes = (5, 7)
family = [frozenset(p for p, b in zip(primes, bits) if b)
          for bits in product([0, 1], repeat=2)]
selected = {p: hits(p, m, d) for p in primes}


def term(a, z):
    return prod((density(p) - ((z[0] % p, z[1] % p) in selected[p])
                 for p in a), start=F(1))


for p in primes:
    vals = [term({p}, z) for z in box(p)]
    v = density(p)
    assert sum(vals) == 0
    assert sum(x*x for x in vals) == p*p*v*(1-v)
    assert sum(map(abs, vals)) == 2*p*p*v*(1-v)

n = 83
grid = list(box(n))
values = {a: [term(a, z) for z in grid] for a in family}
for a, b in product(family, repeat=2):
    u = a | b
    q = prod(u)
    assert q <= n
    full = [term(a, z)*term(b, z) for z in box(q)]
    diag = prod((density(p)*(1-density(p)) for p in a), start=F(1)) if a == b else 0
    assert sum(full) == q*q*diag
    assert sum(map(abs, full)) <= q*2**len(u)
    actual = sum(x*y for x, y in zip(values[a], values[b]))
    assert actual <= (n*n*mass(a) if a == b else 0) + 3*n*2**len(u)
g = sum(map(mass, family))
survivors = [z for z in grid if all((norm(m, z)-d) % p for p in primes)]
candidates = []
for z in grid:
    h, rem = divmod(norm(m, z)-d, 4)
    if rem == 0 and h > max(primes) and prime(h):
        candidates.append(z)
assert candidates and set(candidates) <= set(survivors)
assert all(sum(term(a, z) for a in family) == g for z in survivors)
assert len(candidates)*g*g <= len(survivors)*g*g <= n*n*g + len(family)**2*3*n*2**2
print("Period and partial box correlations:", len(family)**2)
print("Grid points, survivors, prime heights, mass:", n*n, len(survivors), len(candidates), g)
