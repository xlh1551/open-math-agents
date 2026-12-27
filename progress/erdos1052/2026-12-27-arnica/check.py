"""Independent exact tests for the unpaid quotient and the descent bound."""
from fractions import Fraction as Q
from itertools import product
from math import prod

if not __debug__:
    raise SystemExit("Assertions required")

# Every subset of the first twelve possible odd leaf exponents.
# Including composite exponents only enlarges this family of tests.
series = 0
for b in range(3, 50, 2):
    terms = [Q(1, 2**v-2) for v in range(b+2, b+26, 2)]
    totals = [Q(0)]
    for term in terms:
        totals += [s+term for s in totals]
    assert 21*2**b*max(totals) <= 8
    if b == 3:
        assert 1-2*(Q(1, 6)+max(totals)) >= Q(4, 7) > Q(1, 2)
    series += len(totals)
print("Odd leaf series comparisons", series)

# H is the quotient for b|c with c=b*m odd. The upper dyadic
# approximation is unique and its deficit violates the leaf bound.
pairs = 0
for b in range(3, 100, 2):
    A = 2**b
    for m in range(3, 62, 2):
        c = b*m
        H, rem = divmod(2**c+1, A+1)
        assert rem == 0
        j = (H-1).bit_length()
        assert j == c-b and H < 2**j < 2*H
        ratio = Q(H, 2**j)
        assert Q(A, A+1) < ratio < 1
        assert 21*A*(1-ratio) > 16
        pairs += 1
print("Nested quotient gaps", pairs)

# Disjoint factors in small shifted forests. The graph is built
# arithmetically and the inputs are filtered by the joint divisibility
# consequences (no duplicated ordinary factor and a clean input).
def factors(x):
    out = []
    p = 2
    while p*p <= x:
        while x % p == 0:
            out.append(p)
            x //= p
        p += 1
    return out + ([x] if x > 1 else [])


def forest(F, S):
    T = set(factors(F)) - S - {2}
    stack = list(T)
    while stack:
        q = stack.pop()
        for p in set(factors(q+1)) - S - {2} - T:
            stack.append(p)
            T.add(p)
    return T


def cost(T, S):
    return sum(p in S for q in T for p in factors(q+1))


accepted = 0
for z in (41, 53):
    S = {11, 17, 19, z, 79}
    for F in range(3, 3001, 2):
        ps = factors(F)
        if len(ps) != 2 or ps[0] == ps[1] or set(ps) & S:
            continue
        T = forest(F, S)
        all_factors = ps + [p for q in T for p in factors(q+1)]
        if any(all_factors.count(p) > 1 for p in T):
            continue
        X, Y = (forest(p, S) for p in ps)
        assert T == X | Y and not X & Y
        assert cost(T, S) == cost(X, S)+cost(Y, S)
        assert F*prod(q+1 for q in T) == prod(T)*prod(p for p in all_factors if p in S or p == 2)
        accepted += 1
assert accepted
print("Disjoint forest and balance tests", accepted)

# Cost gaps are exact differences. Each prime transition costs at
# least one extra unit before passing to the next largest prime.
bounds = 0
for C, Cf, Ca in product(range(1, 65), repeat=3):
    if Ca <= Cf < C:
        assert 1 + (1+Cf-Ca)*2**(Ca-1) <= 2**(C-1)
        bounds += 1
    if Ca <= C:
        assert (1+C-Ca)*2**(Ca-1) <= 2**(C-1)
print("Strict descent cost triples", bounds)
