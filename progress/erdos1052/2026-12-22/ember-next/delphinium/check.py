"""Check both scaled square brackets and the bit-position calculation."""
from math import isqrt

first = two = isolated = runs = 0
for w in range(3, 97):
    W = 1 << w
    top = isqrt(W)
    for z in set(range(3, min(4096, top)+1, 2)) | {top-(top+1)%2}:
        if z <= 1:
            continue
        assert z*z <= W
        q = W+z
        R = 4*W
        N = R+2*z
        assert (N-1)**2*W < R**2*q < N**2*W
        Y = 2*W*31-z
        assert R*32-N == 2*Y
        first += 1
        V = (z-1)&(1-z)
        v = V.bit_length()-1
        if v%4:
            isolated += 1
            continue
        if z == V+1:
            continue
        rest = z-1-V
        L = (rest & -rest).bit_length()-1
        s = rest >> L
        leading = Y//V+2
        assert (leading & -leading) == 1 << (L-v)
        assert 2*L < w and (Y//(1 << L)+1+s)%(1 << (w-L)) == 0
        runs += 1

for v in range(4, 161, 4):
    V = 1 << v
    for j in range(121):
        T = 1 << j
        W = V*V*T
        R = 16*W*T
        q = W+1+V
        M = R+8*T*(V+1)
        assert M*M-R*R*q//W == 64*T*T*(V+1)**2
        assert (M-3)**2*W < R**2*q < (M-2)**2*W
        assert (32*R-M+2)%8 == 2
        two += 1
print(first, "brackets,", isolated, "wrong first run lengths,", runs, "second run lengths,", two, "two-bit brackets")
