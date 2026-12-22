"""Bracket errors, shifted prefix lists and the two-remainder carry."""
from math import isqrt
from itertools import product

window = [0, 1, 3, 7, 15, 30, 31, 60, 61, 63, 120, 121, 123, 127]
assert [j for j in window if 8 <= j <= 15] == [15]
assert all(j%8 != 2 for j in window)
sums = [(a+b)%240 for a, b in product(window, repeat=2)]
assert 70 in sums and 75 in sums
assert len(sums) == 196 and all(s < 71 or s > 74 for s in sums)
carries = set()
for i in range(7):
    S = 1 << i
    M = 80 + 240*i
    for E in range(5*S+1, 8*S+1):
        for x in range(4*S):
            T = S*M-x-E
            total = (x//S+T//S)%240
            assert 71 <= total <= 74
            carries.add(total)
assert len(carries) == 4

count = above = 0
for n in range(6, 62, 2):
    N = 1 << n
    for w in (2*n-1, 2*n+1, 2*n+7, 3*n+5):
        W = 1 << w
        c = (2*W)//N
        hi = min(isqrt(W), N-1)
        examples = set(range(N//2+1, min(hi+1,N//2+2001), 2))
        examples.update(range(hi-(1-hi%2), max(hi-2000,N//2), -2))
        for z in examples:
            q = W+z
            R = 2*W*c
            M = c*(2*W+z)
            U = 4*W*c*c*q
            a = isqrt(U)
            T = M-a-1
            assert R <= a < M and a*a*W < R*R*q < (a+1)**2*W
            assert 4*N*T < 2*z*z < 4*N*T+5*N
            above += 2*z*z >= 4*N*(T+1)
            count += 1
print(count, "second brackets,", above, "where flooring loses a unit,", len(sums), "pairs,", sorted(carries))

n, w, z = 12, 23, 2161
N, W = 1 << n, 1 << w
c = 2*W//N
T = c*(2*W+z)-isqrt(4*W*c*c*(W+z))-1
assert N-z == 0b11110001111 and z*z <= W and z%15 == 2*W%15 and z%16 == 1
assert T == 569 and z*z//(2*N) == 570
assert T%15 not in (0, 1, 3, 7)
