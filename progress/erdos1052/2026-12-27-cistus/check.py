"""Free terminal constants, products and geometric remainder."""
from fractions import Fraction as F
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Enable assertions for verification")

def prime(q):
    return q>1 and all(q%d for d in range(2,isqrt(q)+1))

primes = [2**j-1 for j in range(1,14) if prime(2**j-1) and (2**j-1)%6 == 1]
assert primes == [7,31,127,8191]
left = [570724,565790,52632,526316]
right = [541876,477539,0,0]
rate = F(1251,1250)
Y = [(q-F(c,10**6))/(q+1) for q,c in zip(primes,left)]
assert Y == [F(1607319,2000000),F(3043421,3200000),
             F(15868421,16000000),F(2047618421,2048000000)]
for q,c,y in zip(primes,right,Y):
    j = q.bit_length()
    assert rate**j*(q-F(c,10**6))/(q+1) >= y
tail = 1-2*F(1,2**15)/(1-F(1,4))
assert tail == F(12287,12288)
for a in (False,True):
    lower = tail*prod(y for q,y in zip(primes,Y) if not (a and q==31))
    assert 0 < lower < 1
    print("exception at 11",a,"lower bound",lower)
