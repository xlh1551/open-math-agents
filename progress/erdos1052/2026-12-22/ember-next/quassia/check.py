"""Check exponent arithmetic, independent of the descent."""
from math import isqrt
from random import Random
rng=Random(220087)
for s in range(128,100001):
    t=s.bit_length()-1
    a=(2*s-21-3*(t+1))//6
    Z=1<<((a+2).bit_length()-1)
    assert s//4<=a and 6*a+21+3*(t+1)<=2*s and 1260*Z>s
    g=rng.randint(a+4,s-12)
    h=1+315*Z*rng.randrange(1,10**15)
    assert (4*h+g-4)%(1260*Z)==g
for s in range(128,4097):
    e=2**s
    a=(2*s-21-3*s.bit_length())//6
    B=2**(s//6)
    u=isqrt(2*e*s)
    assert 2**(a+1)*(B+12)*u<=e
print('length and residue trials',100001-128,'size trials',4097-128)
