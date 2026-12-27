"""Exact checks of the cost-five cutoffs and the two exceptional branches."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod

if not __debug__:
    raise RuntimeError("Enable assertions to run the checks")

Q = 2**32
rate = F(1251,1250)
assert 3*79**5 < 2*2**33
assert 2**32*Q**27 < 2**1025
assert Q > 32
assert (1-F(1,Q))**32 >= 1-F(32,Q) > 0
for t in (41,53):
    rows = list(combinations_with_replacement((11,17,19,t,79),5))
    possible = [(prod(row), prod(row).bit_length()) for row in rows]
    valid = [(M,m) for M,m in possible if 2*2**m < 3*M]
    assert len(rows) == 126 and len(valid) == (78 if t == 41 else 73)
    assert all(M < 2**m and m <= 32 for M,m in valid)
    print("support",t,"quintuples",len(rows),"preliminary candidates",len(valid),
          "largest m",max(m for _,m in valid))

assert (11**2+1)%61 == 0 and (61+1)%31 == 0
assert (31+1)*(61+1) % 64 == 0
assert (31+1)*(61+1) % 128 != 0
assert F(31,32)*F(61,62) == F(1891,1984)
assert 17**4+1 == 2*41761
assert 41761+1 == 2*7*19*157
y = (7-F(570724,10**6))/8
w = rate**3*(7-F(541876,10**6))/8
assert w >= rate**2*y
for a,b in product((0,1),repeat=2):
    high = 5-a-b
    paid = 2*high + 7*a
    d = 15 if a else 10
    assert paid == d-2*b
    print("exceptions",a,b,"high bases",high,"minimum paid",paid,"adjusted reserve",d)
for a in (0,1):
    j = 2 if a else 4
    cap = F(2,3)*(1+F(1,2**17))*(1+F(1,11**j))*(1+F(1,17**4))**4
    for t in (41,53):
        # For the last four primes, compare their distinct fourth
        # powers against the uniform bound used for all four entries.
        starts = [11**j,17**4,19**4,t**4,79**4]
        direct = F(2,3)*(1+F(1,2**17))*prod(F(x+1,x) for x in starts)
        assert direct <= cap
    print("exception at 11",a,"uniform upper bound",cap)
