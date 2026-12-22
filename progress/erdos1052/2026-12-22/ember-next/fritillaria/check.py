"""Independent tests of odd roots and the parity obstruction at the next bit."""
from random import Random
rng = Random(10522312)
for v in range(1, 12):
    M = 2**v
    for n in range(1, 56):
        assert len({pow(d, 2*n+1, M) for d in range(1, M, 2)}) == M//2
print('605 permutations on odd residues checked')
for _ in range(20000):
    v, n = rng.randrange(1, 135), rng.randrange(1, 300)
    d, a = rng.randrange(1, 2**150, 2), rng.randrange(1, 2**100, 2)
    M = 2**v
    b = -pow(d, n, 2*M) % (2*M)
    T = d*(M*a*a+b*b) % (2*M)
    assert (T-pow(d, 2*n+1, 2*M)) % (2*M) == M
    z = (d+M) % (2*M)
    assert pow(z, 2*n+1, 2*M) == T
    assert (z-d) % (2*M) == M
print('20000 next-bit tests passed')
