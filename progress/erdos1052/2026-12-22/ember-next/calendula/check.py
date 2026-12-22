"""Check the integer edges of the signed window by taking square roots."""
from math import isqrt
if not __debug__:
    raise SystemExit("Enable assertions")

count = 0
for k in range(4097):
    Y = 16384 << k
    lower = Y-isqrt((18*Y*Y-8)//16)
    upper = Y-isqrt((3*Y*Y-1)//4)-1
    assert lower <= -993*(2**k) and upper >= 2195*(2**k)
    if k == 0:
        assert (lower,upper) == (-993,2195)
for v in range(14,45):
    Y = 1<<v
    B = 2*Y*Y
    for r in range(-993,2196):
        Q = 1+2*(Y-r*(1<<(v-14)))**2
        assert 3*B+4 <= 4*Q and 8*Q <= 9*B
        count += 1
e = 10369*54547
assert e == 565597843 and pow(2,e//2,e) == e-343
assert e.bit_length()-1 == 29 and e<2**39
assert (e-29)//2 == 282798907 and (e-29)%2 == 0
print("Dyadic intervals, signed samples",4097,count)
print("Composite exponent, residue, first width",e,-343,(e-29)//2)
