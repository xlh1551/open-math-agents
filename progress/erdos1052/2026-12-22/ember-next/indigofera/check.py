"""Exercise exact and truncated cancellation of a nonzero denominator."""
from random import Random
rng = Random(10522612)
cases = [0, 0]
for _ in range(40000):
    f = rng.randrange(0, 100)
    c = rng.randrange(1, 2**18, 2)
    B = 2**f*c
    x = rng.randrange(2, 2**24)
    z = B*x
    p = (z-1).bit_length()+rng.randrange(0, 4)
    t = rng.randrange(0, 170)
    k = max(0, t-f)
    d = x + (rng.randrange(1, 2**18)<<k)
    u = rng.randrange(7, 1500, 2)
    n = rng.randrange(1, 100)
    assert (d*B-z) % 2**t == 0
    assert 1<x<=2**(p-f) and (d-x)%2**k == 0
    assert min(4*t,u)-4*(2*n+1)*p <= min(4*k,u)-4*(2*n+1)*(p-f)
    cases[t >= f] += 1
print(cases[0], 'truncated and', cases[1], 'exact cancellations checked')
