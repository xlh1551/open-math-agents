"""Check numerical consequences of the support-53 denominator test in integers."""
from fractions import Fraction
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
labels = (11, 17, 19, 53, 79)
powers = (512, 8192, 262144, 4096)
block = prod(p**(j//256) for p, j in zip(labels[1:], powers))
assert all(j % 256 == 0 for j in powers)
assert 2**6110 < block < 2**6111
height = 256*6110
assert height == 1564160
# Directly recompute from the four exponents, independently of the blocking.
assert 2**height < prod(p**j for p,j in zip(labels[1:],powers))
print("Four-base lower exponent", height)
print("Denominator exponent, excluded count, minimum remaining count")
caps = []
for k in range(11, 16):
    h = ((height * 16)//(2**k)-70)//16
    assert (5+k)**16 <= 2**70
    assert (70+16*h)*2**k <= 16*height < (70+16*(h+1))*2**k
    # Check the full bound directly, with no fractional exponent estimate.
    assert ((5+k)*2**h)**(2**k) <= 2**height
    caps.append(h)
    print(h, k, k+1)
assert caps == [759,377,186,91,43]

assert Fraction(122*32*62,121*31*61) == Fraction(128,121)
print("Binary cost cap, denominator exponent, prime threshold exponent, minimum count")
for cost,w,k,t in [(14,89,14,0),(12,76,11,11),(12,76,10,23),(12,76,9,47),(12,76,8,95)]:
    assert 2*79**cost <= 2**(w+1)
    assert 121*2**(w-7) <= 2**w
    e = w+t*(w-5-k)
    assert (5+k)**16 <= 2**70 and (70+16*e)*2**k <= 16*height
    assert ((5+k)*2**e)**(2**k) <= 2**height
    print(cost,w,t,k+1)
