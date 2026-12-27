"""Independent integer and rational checks for terminal counting and scaling."""
from fractions import Fraction
from itertools import product
from math import prod


def check_marks(S, d):
    b = 8*d+7
    marks = {(prod(s**j for s,j in zip(S,v)) << i) - 1
             for v in product(range(d), repeat=5) for i in range(b+1)}
    assert len(marks) == (b+1)*d**5
    hits = 0
    for r in range(3, min(2**b, 250000), 2):
        x = r+1
        x //= x & -x
        paid = 0
        for p in S:
            while x % p == 0:
                x //= p
                paid += 1
        if x == 1 and paid < d:
            assert r in marks
            hits += 1
    return hits


for s in (41, 53):
    count = sum(check_marks((11,17,19,s,79),d) for d in range(1,6))
    print("Fourth prime", s, "terminal-form hits over five boxes", count)
    assert count > 100

for d in range(1,129):
    b, B = 8*d+7, 11*79**d
    assert 2*d*B < 2**b
    # Odd exponents strictly above b have spacing at least two.
    free = sum(Fraction(2**b,2**v-2) for v in range(b+2,b+34,2))
    assert free <= Fraction(8,21)
    assert 2*B*(d-1+free) < 2**b
    assert d*((b+1)*d**5+b) <= 31*d**7
print("Weight and overhead checks passed through d = 128")


def rate(K):
    if K < 128:
        u = K-3
    else:
        d = 1 << ((K.bit_length()-8)//7)
        assert 128*d**7 <= K < 4**7*d**7
        b = 8*d+7
        L = K+31*d**7
        u = L//d+1
        assert K-3+d*((b+1)*d**5+b) <= L < u*d <= L+d
        assert 4*u*d <= 5*K
    assert 0 <= u and u**7 <= 5**7*K**6


for K in range(3,100001):
    rate(K)
for h in range(7,2049):
    rate(1 << h)
    rate((1 << (h+1))-1)
print("Rate checked for 3 to 100000 and both endpoints of dyadic intervals 7 to 2048")
