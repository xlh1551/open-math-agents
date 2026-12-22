"""Independent integer tests of both phase tables, the square bounds and prefix extraction."""
from math import isqrt
from itertools import product

phases = 0
for j, u in product(range(4), [1, 3]):
    s = (2**j - 1)**2
    assert (2**u*s + 1 - 2**((j+u)%4)) % 3
    assert (s + 2**u - 2**j) % 5
    phases += 2
print(phases, "phase exclusions")

windows = 0
for m in range(2, 65):
    U = 1 << m
    W = U//4
    zmax = isqrt(U)
    for z in set(range(1, min(zmax, 2048)+1)) | {zmax, zmax-1}:
        q = U-z
        L = 2*(U+q)-1
        assert L*L*W < (2*U)**2*q < (L+1)**2*W
        for h in [5, 9, 21]:
            P = 2**h*2*U - L-1
            assert P % 2 == 0 and (P-2*z)%15 == 0
        windows += 1
print(windows, "top-end checks")

hits = 0
for h, j, k in product(range(3, 14), range(9, 24), range(1, 6)):
    if h >= j or j-h > 11:
        continue
    X, A, W = 2**(j-h), 2**j, 2**k
    if A*W % X**2:
        continue
    M = A*W//X**2
    for D in range(X, 2*X):
        d = A-D
        q, T = divmod(M*D**2, A)
        if not T:
            continue
        q, T = q+1, A-T
        for v in range(j-h+1):
            R = 1 << v
            if R**2*T >= A:
                break
            L = isqrt(R**2*q//W)
            if L**2*W == R**2*q:
                continue
            assert L*X < R*D < (L+1)*X
            assert ((d-1) >> (j-h-v)) + L+1 == 2**h * R
            hits += 1
assert hits
print(hits, "scaled prefix checks")
