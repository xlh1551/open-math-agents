"""Arithmetic checks for the large entries and exceptional exponents."""
from itertools import product
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

cut = 2**50
# When m <= 25 there are at most 20 places outside the five bases.
limit = 2**25*cut**20
assert limit == 2**1025
for s in (11,17,19,41,53,79):
    exponent = 512 if s == 11 else 256
    assert s**exponent > limit
    print(s, "exponent", exponent, "bits", (s**exponent).bit_length())

for base, first, step in [(11,2,4),(17,4,8)]:
    values = []
    a = first
    while base**a < cut:
        values.append(a)
        a += step
    assert values == ([2,6,10,14] if base == 11 else [4,12])
    print(base, "exceptional exponents below cutoff", values, "first over", a)

for q in (7, 13, 31, 61, 157, 41761):
    assert all(q % d for d in range(2,isqrt(q)+1))
assert 11**2+1 == 2*61 and 61+1 == 2*31
assert 17**4+1 == 2*41761 and (41761+1) % (7*157) == 0
assert (13+1) % 7 == 0

for t in (41,53):
    for a,b in product((0,1),repeat=2):
        high = {11,17,19,t,79}
        if a:
            high.remove(11)
        if b:
            high.remove(17)
        assert 2*len(high) == 10-2*(a+b)
        print(t, "exceptions", a,b, "large powers guaranteed", 2*len(high))
