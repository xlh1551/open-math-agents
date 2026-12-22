"""Independent integer checks of the two higher-order comparisons."""
from math import isqrt

count = tails = ones = 0
for w in range(2, 149):
    W = 1 << w
    R = 128*W**4
    N = R+64*W**3-16*W**2+8*W-5
    assert N == isqrt(R**2*(W+1)//W)
    assert N**2*W < R**2*(W+1) < (N+1)**2*W
    assert ((32*R-N-1)//2)%8 == 2
    ones += 1
    limit = isqrt(isqrt(W))
    for z in set(range(3, min(4096, limit)+1, 2)) | {limit-(limit+1)%2}:
        if z <= 1:
            continue
        assert z**4 <= W
        R = 16*W**3
        N = R+8*W**2*z-2*W*z**2+z**3
        assert (N-1)**2*W < R**2*(W+z) < N**2*W
        assert N*N-R*R*(W+z)//W == 20*W**2*z**4-4*W*z**5+z**6
        Y = 2*W*31-z
        P = 4*W*Y+z*z-1
        Q = 32*R-N
        assert Q == 2*W*(P+1)-z**3
        count += 1
        if Y%16 == 15:
            V = (z-1) & (1-z)
            t = (z-1)//V
            assert V >= 16 and W%(8*V) == 0 and (P//(2*V))%8 == t%8
            if (P//(2*V))%16 == 15:
                assert (Q//V)%8 == 2
                tails += 1
assert tails
print(ones, "unit gaps,", count, "larger gaps,", tails, "forced forbidden words")
