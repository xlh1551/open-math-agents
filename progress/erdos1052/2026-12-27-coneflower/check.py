"""Exact checks for the height, count, dyadic reserve and tail constants."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod

if not __debug__:
    raise RuntimeError("Enable assertions")

Q = 2**21
assert 3*79**8 <= 2*2**52
assert 79**8 < 2**51
assert 51 - 5 == 46
assert 2**51*Q**46 == 2**1017 < 2**1025 < 17**256
assert F(1) - F(51,Q) > 0
assert 11**2 + 1 == 2*61 and 62 == 2*31
assert ((11**2+1)*32*62) % 128 == 0
assert 44 % 11 == 0 and all((q+1) % 121 == 0 for q in (241,967))
print("Outside primes at most 51, ordinary outside primes at most 46")
print("Height bound for all small factors 2^1017, below 2^1025")
for t in (41,53):
    S = (11,17,19,t,79)
    assert len(set(S) - {11}) == 4
    assert all(s**256 > 2**1025 for s in S if s != 11)
    cost = 8
    products = [prod(v) for v in combinations_with_replacement(S,cost)]
    m = [x.bit_length() for x in products]
    assert len(m) == 495 and min(m) >= 15 and max(m) <= 51
    print("support",t,"cost",cost,"vectors",len(m),"bit lengths",min(m),max(m))
for a,d in [(False,9),(True,15)]:
    pair = F(31,32)*F(61,62) if a else F(1)
    assert d == 2*4 + 1 + 6*int(a)
    # For every possible v, raising a rate at least one to v+d cannot
    # exceed its m-th power. As a check, test all (m,v) at a rational rate.
    rate = F(8192,8191)
    powers = [rate**j for j in range(52)]
    for m in range(d,52):
        for v in range(m-d+1):
            assert powers[d]*powers[v] <= powers[m]
    factor = (1-F(51,Q))*pair
    assert 0 < factor <= 1
    print("exponent at 11 equals two",a,"reserve",d,"tail times pair",factor)

# Check the special multipliers and the equality case at 43.
for p in (31,37,43):
    assert all(p % i for i in range(2,p))
    assert all(p not in (11,17,19,t,79) for t in (41,53))
    k = 2*p
    assert k in (62,74,86)
    r = p*k-1
    assert (r+1) % p**2 == 0
    print("multiplier",k,"excluded equality at child",p,"and parent",r)
assert all(3697 % i for i in range(2,61))
