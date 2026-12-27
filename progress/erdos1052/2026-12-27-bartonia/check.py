"""Cross-check the complementary quotients and growth inequalities."""
from math import gcd


def H(d):
    value, rem = divmod(2**(5*d)+1, 11*(2**d+1))
    assert not rem
    return value


def admissible(f):
    return all(d%6 == 1 for d in range(1,f+1) if f%d == 0)


cases = 0
for b in range(13, 3001, 6):
    if not admissible(b):
        continue
    hb = H(b)
    assert hb%8 == 3
    assert gcd(hb, 11*17*19*41*53*79) == 1
    for a in range(13, b, 6):
        if b%a:
            continue
        ha = H(a)
        quotient, rem = divmod(hb, ha)
        assert not rem
        low = 2**(4*(b-a))
        u = 2**a
        assert low < quotient and u*quotient < (u+1)*low
        cases += 1
print("Tested strict quotient estimates on", cases, "divisor pairs")
assert cases > 0

for k in range(1,201):
    assert k**6 <= 65*3**k
    for x in range(2,80):
        assert (x*k+2)**6 <= (x+1)**6*3**(2*k)
print("Checked the exponent step for 1 to 200 and 2 to 79")
print("At total cost at most 20 the exponent on the prime is at most 81")
assert 162**6 <= 65*3**24 < 163**6
