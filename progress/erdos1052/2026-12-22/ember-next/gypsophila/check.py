"""Test the congruences with exact right-side data, omitting the impossible size cap."""
from random import Random
rng = Random(10522412)
cases = [0, 0]
for _ in range(24000):
    v = rng.randrange(2, 115)
    m = rng.randrange(v+1, 3*v+2)
    Z, M = 1 << v, 1 << min(m, 2*v)
    z = rng.randrange(3, 2**35, 2)
    n = rng.randrange(1, 900)
    L = 2*n+1
    d = (z-Z*pow(z, 1-4*n, M)*pow(L, -1, M)) % M
    a = pow(d, -n, M)
    y = a*z**n
    assert (y-1) % Z == 0 and y>1
    assert (pow(z, L, M) - pow(d, L, M) - Z*d*a*a) % M == 0
    assert (pow(y, L, M) - 1 - n*Z*a**4) % M == 0
    left = L * pow(z, 4*n, M) * (y-1)
    assert (left - n*Z) % M == 0
    assert left > n*Z and left >= M
    cases[m >= 2*v] += 1
print('Passed', cases[0], 'cases with m < 2v and', cases[1], 'with m >= 2v')
