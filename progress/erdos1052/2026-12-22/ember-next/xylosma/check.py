"""Test square comparisons and nested quotient extraction using integers."""
from itertools import product

sides = [[], []]
for j, u in product(range(4), (1, 3)):
    y = (2**j-1)**2
    for side, (m, q) in enumerate((((j+u)%4, 2**u*y+1), (j, y+2**u))):
        w = 2**((m+2)%4)
        if (q-3*w)%15 == 0 and ((2*w)**2-1)%15 == 0:
            sides[side].append((j, u))
assert sides == [[], [(1, 3), (3, 1)]]
print("surviving rows, lower and upper", sides)

def cube_root(n):
    low, high = 0, 1 << ((n.bit_length()+2)//3)
    while low+1 < high:
        mid = (low+high)//2
        if mid**3 <= n:
            low = mid
        else:
            high = mid
    assert low**3 <= n < high**3
    return low

tests = hits = 0
for m in range(3, 105):
    W = 1 << (m-2)
    R = 8*W**2
    limit = cube_root(2*W)
    for z in set(range(1, min(2048, limit)+1, 2)) | {limit - (limit+1)%2}:
        q = W+z
        N = R+4*W*z-z*z
        assert R*R*q - W*N*N == W*(8*W*z**3-z**4)
        assert N*N*W < R*R*q < (N+1)**2*W
        for h in (5, 9, 21):
            P = (R << h)-N-1
            Y = 2*W*(2**h-1)-z
            assert P == 4*W*Y+z*z-1 and P%2 == 0
            assert P//(2*W) == 2*Y
            if P%15 == Y%15 == 0:
                hits += 1
                assert (q-3*W)%15 == 0 and ((2*W)**2-1)%15 == 0
            tests += 1
assert hits
print(tests, "nested prefix checks including", hits, "double multiples of 15")
