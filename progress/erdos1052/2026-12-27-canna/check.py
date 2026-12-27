"""Exact tests of the inequalities used to charge normalized factors."""
from fractions import Fraction as F
from itertools import product
from math import comb


def check_sign(t):
    y = 2**t
    assert (1 + F(2,y))/2 < F(4,7)
    assert 1 - F(1,y) > F(1,2)
    # Odd leaf exponents start at t+2 and advance by at least two.
    weight = sum(F(1,2**v-2) for v in range(t+2,t+130,2))
    assert 2*weight <= F(16,21*y)


def check_rounding(d, m):
    t = 8*d+7
    y = 2**t
    assert 1 < m <= 79**d and m%2 == 1 and y >= 4*m
    # Test the closest possible integers on either side of the odd m.
    lo = 1-F(1,y)
    hi = 1+F(2,y)
    assert lo*(m+1) > m
    assert hi*(m-1)/m <= 1-F(1,2*m)
    assert hi/(2*m) <= 1-F(1,2*m)
    assert 2*m <= 11*79**d


for t in range(5,258,2):
    check_sign(t)
print("Tested odd cutoffs 5 to 257")

count = 0
for s in (41,53):
    primes = (11,17,19,s,79)
    for d in range(2,10):
        def prices(k, room):
            if k == len(primes):
                yield 1
                return
            for a in range(room+1):
                for rest in prices(k+1,room-a):
                    yield primes[k]**a * rest
        for m in prices(0,d-1):
            if m > 1:
                check_rounding(d,m)
                count += 1
print("Prices across both sets", count)
assert count == 2*sum(comb(d+4,5)-1 for d in range(2,10)) == 5988

for d in range(129):
    b = 8*d+7
    assert d*(b+1)*d**5 <= 16*d**7
for d in range(1,7):
    for costs in product(range(1,8),repeat=4):
        marks = sum(c<d for c in costs)
        assert len(costs) <= sum(costs)
        assert d*len(costs) <= sum(costs)+d*marks
print("Aggregation and mark counts passed")
