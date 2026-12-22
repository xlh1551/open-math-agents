"""Check the two cleared congruences independently of the Lean size argument."""
from random import Random

rng = Random(10522212)
for side in ('left', 'right'):
    checked = 0
    for _ in range(12000):
        t, m, v = (rng.randrange(2, 92) for _ in range(3))
        M = 1 << min(t, m, v)
        n = rng.randrange(1, 130)
        z = rng.randrange(3, 2**25, 2)
        B = rng.randrange(1, z, 2)
        d = z * pow(B, -1, 2**t) % (2**t) + (rng.randrange(1, 100) << t)
        X = -pow(d, n, M) % M
        Y = -pow(X, -1, M) % M
        a, b = (X, Y) if side == 'left' else (Y, X)
        T = d * (2**v * a*a + b*b) % M
        assert (a*b+1) % M == 0
        if side == 'left':
            assert (T * pow(z, 2*n, M) - z * pow(B, 2*n-1, M)) % M == 0
        else:
            assert (T * pow(B, 2*n+1, M) - pow(z, 2*n+1, M)) % M == 0
        checked += 1
    print(side, checked, 'modular checks passed')
