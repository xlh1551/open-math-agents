"""Exact checks for the height, count, dyadic reserve and tail constants."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod

if not __debug__:
    raise RuntimeError("Enable assertions")

Q = 2**24
assert 3*79**7 <= 2*2**46
assert 79**7 < 2**45
assert 45 - 5 == 40
assert 2**45*Q**40 == 2**1005 < 2**1025 < 17**256
assert F(1) - F(45,Q) > 0
assert 11**2 + 1 == 2*61 and 62 == 2*31
assert ((11**2+1)*32*62) % 128 == 0
assert 44 % 11 == 0 and all((q+1) % 121 == 0 for q in (241,967))
print("Outside primes at most 45, ordinary outside primes at most 40")
print("Height bound for all small factors 2^1005, below 2^1025")
for t in (41,53):
    S = (11,17,19,t,79)
    assert len(set(S) - {11}) == 4
    assert all(s**256 > 2**1025 for s in S if s != 11)
    for cost in (6,7):
        products = [prod(v) for v in combinations_with_replacement(S,cost)]
        m = [x.bit_length() for x in products]
        assert min(m) >= 15 and max(m) <= 45
        print("support",t,"cost",cost,"vectors",len(m),"bit lengths",min(m),max(m))
for a,d in [(False,9),(True,15)]:
    pair = F(31,32)*F(61,62) if a else F(1)
    assert d == 2*4 + 1 + 6*int(a)
    # For every possible v, raising a rate at least one to v+d cannot
    # exceed its m-th power. As a check, test all (m,v) at a rational rate.
    rate = F(6000,5999)
    powers = [rate**j for j in range(46)]
    for m in range(d,46):
        for v in range(m-d+1):
            assert powers[d]*powers[v] <= powers[m]
    factor = (1-F(45,Q))*pair
    assert 0 < factor <= 1
    print("exponent at 11 equals two",a,"reserve",d,"tail times pair",factor)
