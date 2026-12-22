"""Check the remaining rows, arithmetic of the width gap, and the rounded upper bound."""
from random import Random

rng = Random(10522712)
for t, w in ((3,3),(7,3),(8,1)):
    for _ in range(18000):
        h = rng.randrange(101, 5001, 2)
        g = rng.randrange(27, 200, 2)
        g += (w-g)%4
        e = 4*h+g-4
        m = g+1-t
        u = m+1-t
        j = (e+u)//2
        assert 2*e-4*h-2*j == 2*t-6
        assert e%4 == w and g-u in (4,12,14)
        q = rng.randrange(64*2**(m-8)+1,65*2**(m-8)+1)
        assert (q-1)//2**(m-8)==64
        assert 64**2*q < 65**2*2**(m-2)
    print('Passed 18000 tests for T =', t)
