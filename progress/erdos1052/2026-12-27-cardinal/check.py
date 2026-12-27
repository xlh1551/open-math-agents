"""Test the minimum and product inequalities using exact integer arithmetic."""
from itertools import combinations_with_replacement
from math import gcd, prod


def verify(xs, A, B, d):
    assert d >= len(xs) and d >= 1 and B > 0
    assert A*prod(x+1 for x in xs) == B*prod(xs)
    assert d*B*prod(xs) <= (d*B)**(1 << len(xs))
    for t, u in zip(range(len(xs), 0, -1), xs):
        assert A < B
        assert A*(u+1) <= B*u
        assert (B-A)*(u+1) <= t*B
        assert d*B*u <= (d*B)**2
        A *= u+1
        B *= u
    assert A == B


cases = repeated = 0
for r in range(6):
    for xs in combinations_with_replacement(range(1, 17), r):
        a, b = prod(xs), prod(x+1 for x in xs)
        g = gcd(a, b)
        verify(xs, a//g, b//g, max(1,r))
        verify(xs, 3*a, 3*b, r+2)
        repeated += len(set(xs)) < len(xs)
        cases += 1
print("Multisets tested at two scales", cases, "with ties", repeated)

# Cancel the odd denominator wherever possible. These samples test
# the complement equation, without imposing the specific sets S.
dyadic = 0
for r in range(1,6):
    for xs in combinations_with_replacement(range(3, 42, 2), r):
        P, X = prod(xs), prod(x+1 for x in xs)
        g = gcd(P, X)
        M, B = P//g, X//g
        if B & (B-1):
            continue
        m = B.bit_length()-1
        assert M%2 == 1 and B == 2**m and r <= m
        if X < 2*P:
            assert M < B < 2*M and m == M.bit_length()
        verify(xs, M, B, m)
        dyadic += 1
assert dyadic > 0
print("Odd multisets with dyadic product", dyadic)

for k in range(3, 2049):
    assert 14*k <= 1 << (2*k)
    for m in {1, k, 7*k-1, 7*k}:
        assert m*2**m <= 2**(14*k)
        assert 14*k*2**m <= 2**(9*k)
print("Exponent comparison passed for 3 through 2048")
