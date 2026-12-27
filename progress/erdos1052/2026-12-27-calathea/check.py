"""Exact integer and rational checks independent of the Lean declarations."""
from fractions import Fraction


def test_round(A, B, P, k):
    Y, rem = divmod(A*2**k+1, A+1)
    if rem:
        return 0
    # Smallest admissible j makes the conclusion hardest.
    j = max(0, Y.bit_length()-P.bit_length())
    j += (Y > P << j)
    price = P << j
    assert Y <= price and (j == 0 or Y > price//2)
    assert B*Y + price <= B*price
    r = Fraction(Y, price)
    old = Fraction(3,4)
    new = old*r
    if new >= Fraction(1,2):
        assert int(2*B*(1-old))+1 <= int(2*B*(1-new)) <= B
    return 1


count = 0
for B in range(3,81):
    for P in range(3,B+1,2):
        for A in [B, B+1, 2*B, 128]:
            for k in range(32):
                count += test_round(A,B,P,k)
print("Rounding checks with exact division", count)
assert count > 1000

for d in range(1,129):
    B, b = 11*79**d, 8*d+7
    A = 1 << b
    assert B <= A and d*(B+b) <= 2**(8*d+4)
    for P in [11, 79, B]:
        for k in (2*b,4*b,6*b):
            assert test_round(A,B,P,k)
    for k in range(1,65):
        assert k**d <= 2**(d*(k-1))
        for x in [1, 2, 7, 1000]:
            assert (k*x+1)**d <= (x**d) * 2**(k*d)

for width in range(16,1025):
    for K in (2**width, 2**(width+1)-1):
        h = K.bit_length()-1
        d = (h-8)//8
        overhead = d*(11*79**d+8*d+7)
        assert h == width and d >= 1 and 16*overhead <= K
        limit = 10 if width >= 128 else 25
        assert h*(K-3+overhead) <= d*limit*K
        assert h*(limit*K//h+1) >= limit*K
        if width in (16,32,64,128,256,512,1024) and K == 2**width:
            print("log2(K)", h, "d", d, "constant", limit)
print("Scale bounds passed at both ends of every dyadic interval from 16 to 1024")
