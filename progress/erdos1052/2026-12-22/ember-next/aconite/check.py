"""Test the forced binary run lengths, including the endpoints."""
from collections import Counter

def trailing_ones(x):
    return ((x+1)&(-x-1)).bit_length()-1

counts = Counter()
for n in range(7, 23):
    N = 1 << n
    w = 3*n-3
    W = 1 << w
    for z in range(N//2+1, N, 16):
        L = N-z
        k = L.bit_length()-1
        K = 1 << k
        assert k >= 1 and 4*K <= N
        Y = 2*W*31-z
        if 2*L < 3*K:
            assert (Y >> (k-1))%8 == 2
            counts["isolated one"] += 1
            continue
        F = N*N-z*z+1
        assert 2*K*N < F <= 4*K*N
        D = 2*N*15+z-1
        P = 4*W*Y+z*z-1
        x, y = D//K, P//(2*K*N)
        assert x%2 == y%2 == 0
        assert trailing_ones(x//2) == n-k-1
        assert trailing_ones(y//2) == n-k-2
        assert (n-k-1)%4 or (n-k-2)%4
        counts["consecutive lengths"] += 1
assert len(counts) == 2
print(dict(counts))
