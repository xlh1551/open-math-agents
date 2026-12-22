"""Check the two integer bounds for q-W at the threshold and on either side."""
from math import isqrt

excluded = 0
possible = 0
for a in range(16, 1025, 4):
    F = 1 << a
    for m in sorted(set(range(19, 35)) | set(range(2*a-12, 2*a+5))):
        W = 1 << (m-2)
        lo = isqrt(W) + 1
        # y < 1 + W(2F+1)/F^2, rounded downward with strict inequality
        hi = (F*F + W*(2*F+1) - 1)//(F*F)
        assert (lo-1)**2 <= W < lo**2
        assert (hi-1)*F**2 < W*(2*F+1) <= hi*F**2
        if m < 2*a:
            assert lo > hi
            excluded += 1
        else:
            assert lo <= hi
            possible += 1
            for t in (3,7,8):
                g = m+t-1
                assert g+12 >= 2*a+14 >= 46
print(excluded, "incompatible pairs below twice the run length")
print(possible, "pairs satisfying the two interval bounds at or above it")
