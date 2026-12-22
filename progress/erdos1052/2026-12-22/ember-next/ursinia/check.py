"""Small independent checks of the 11-cycle, leading digits and bit positions."""
from itertools import product

cycle = {(-pow(2, i, 11)) % 11 for i in range(10)}
assert cycle == set(range(1, 11))
for B in range(1 << 9, 1 << 21, 1 << 9):
    assert all(((B >> i)+1) % 11 for i in range(10)) == (B % 11 == 0)

def ivy(z):
    return all(len(s) % 4 == 0 for s in bin(z)[2:].split("0"))

prefix = killed = bands = sizes = 0
for k in range(7, 20):
    for low in range(2**(k-1), 2**k, 8):
        if not ivy(low):
            continue
        assert low >> (k-4) == 15
        A = low+1
        for high in (0, 11*512, 33*512):
            z = low + (high << k)
            if 128*A <= 121*2**k:
                assert (z >> (k-7)) == 120+128*high
                assert ((z >> (k-7))+1) % 11 == 0
                killed += 1
            else:
                prefix += 1
for u in range(5, 18, 2):
    for L in range(1, 2**u):
        if not ivy((1 << u)-L-1):
            continue
        assert (u-L.bit_length()) % 4 == 0
        for a in range(4, u+1, 2):
            X = 1 << a
            if X <= 8*L and L < X:
                assert 2*L < X and u >= a+3 and (u-a+1) % 4 == 0
                bands += 1
for m,k in product(range(8, 14, 2), range(7, 13)):
    X, Z = 2**m, 2**k
    for A in range(121*Z//128+1, Z+1):
        for q in (X//4+1, 9*X//16-1, 9*X//16, X-1):
            L = A*A*q-2*A
            assert X*Z**2 <= 8*L and L < X*Z**2
            assert 2*L >= X*Z**2 or 16*q < 9*X
            sizes += 1
assert killed and prefix and bands and sizes
print(4095, "cycles,", killed, "forbidden and", prefix, "other prefixes,", bands, "bands,", sizes, "size checks")
