"""Independent arithmetic checks for the intervals in Meadowsweet."""
from math import prod, isqrt, gcd

if not __debug__:
    raise SystemExit("Run with assertions enabled")

def prime(n):
    return n > 1 and all(n%d for d in range(2, isqrt(n)+1))

def center(y, q):
    assert y >= 64 and y < q <= 2*y and prime(q)
    P = prod(p for p in range(2, y+1) if prime(p))
    A = 16*P * (-pow(16*P, -1, q) % q)
    assert A%16 == 0 and A%P == 0 and 16*y <= A < 16*P*q
    assert (A+1)%q == 0 and q < A+1
    assert (256*y)**4 <= 2**y and 4*A+4*y < 256*y*4**y
    assert 3*(4*A+4*y)+40 <= 13*(A-1) and (A-1)%4 == 3
    for i in range(-y, y+1):
        if abs(i) >= 2:
            assert 1 < gcd(A+i, abs(i)) <= abs(i) < A+i
    for e in range(4*A+3*y, 4*A+4*y+1):
        s = e.bit_length()-1
        assert 4*s < 9*y
        assert 4*(A-y-1)+7*y+4 <= e
        assert 4*(A-y-1)+3*s+y//4+5 <= e
    return A

samples = [(64,71)] + [(q-1,q) for q in range(65,1025) if prime(q)]
count = 0
for y,q in samples:
    A = center(y,q)
    if y == 64:
        assert 4*A+192 == 405348645978110491718181312
        assert 4*A+256 == 405348645978110491718181376
    count += y+1
print(len(samples), "centers and", count, "interval entries checked")
