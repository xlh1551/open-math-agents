"""Exact checks of the weighted sieve on small periods and individual large primes."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

if not __debug__:
    raise SystemExit("Assertions required")


def primes(lo, hi):
    return [p for p in range(lo, hi+1) if all(p % d for d in range(2, isqrt(p)+1))]


def banned(p):
    return {0, 2} if p % 3 == 2 else {0}


def rate(p):
    a = len(banned(p))
    return F(a, p-a)


def local(p):
    bad = banned(p)
    lam = rate(p)
    return [-1 if i in bad else lam for i in range(p)]


def families(S):
    for k in range(len(S)+1):
        yield from combinations(S, k)


large = primes(8192, 8500)
for p in large:
    v = local(p)
    assert max(map(abs, v)) <= 1
    assert sum(v) == 0 and sum(w*w for w in v) == p*rate(p)
print("Large prime periods", len(large))

# Smaller primes make a full product period accessible. Check all cross
# terms by summing directly over the first coordinate.
S = [5, 7, 11, 13]
L = prod(S)
values = {p: local(p) for p in S}
terms = {A: [prod(values[p][i % p] for p in A) for i in range(L)] for A in families(S)}
weights = {A: prod(rate(p) for p in A) for A in terms}
for A, u in terms.items():
    for B, v in terms.items():
        actual = sum(x*y for x, y in zip(u, v))
        assert actual == (L*weights[A] if A == B else 0)
G = sum(weights.values())
assert G == prod(1+rate(p) for p in S)
assert G*sum(all(i % p not in banned(p) for p in S) for i in range(L)) == L
print("Period, subsets, cross terms", L, len(terms), len(terms)**2)

# Incomplete periods with the size and fourth-power conditions.
D = max(S)
T = [A for A in terms if prod(A) <= D]
assert len(T) <= D
mass = sum(weights[A] for A in T)
for N in (D**4, D**4+123, 7*L+41):
    q, b = divmod(N, L)
    assert N >= D**4
    passed = sum((q+(i < b)) for i in range(L) if all(i % p not in banned(p) for p in S))
    energy = sum((q+(i < b))*sum(terms[A][i] for A in T)**2 for i in range(L))
    assert passed*mass**2 <= energy <= N*mass+3*len(T)**2*D**2
    assert passed*mass <= 4*N
    print("Interval, survivors, retained subsets", N, passed, len(T))

for s in range(1, 10001):
    for k in (15872*s, 15872*(s+1)-1):
        assert 4*128*31*s <= k <= 31744*s
        assert 127*s+2 <= 2*k
assert 4*31*128 == 15872
print("Scale boundaries", 2*s)
