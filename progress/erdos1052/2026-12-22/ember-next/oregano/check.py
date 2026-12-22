"""Independent finite arithmetic tests for the constants and shifts."""
if not __debug__:
    raise SystemExit("Assertions must be enabled")

cases = 0
for W in range(1, 41):
    I, H = 32*W**2, 64*W**2
    assert H == 2*I
    assert (2*W)**4 <= H**2 and 2025*W**14 <= H**7
    for B in {1,W,W**2-1,W**2} - {0}:
        for q in range(1, W+1):
            C = q*q+4*B
            linear = 4*W+q
            quad = C+16*q*W
            cost = linear**2*quad+C**2
            assert linear <= 5*W and quad <= 21*W**2
            assert cost <= 550*W**4 <= I**2 and I+C <= H
            cases += 1
    for r in range(10):
        for i in range(10):
            for j in range(10):
                assert H**r*(I**(i+2*(j+1))+I**(i+2+2*j)) == H**(r+1)*I**(i+1+2*j)
print(cases, "coefficient checks and 40000 recurrence checks")

cases = 0
for p in range(23,2001,2):
    n = (p-1)//2
    k = (p+5)//4
    L = 9*k*p
    s = p.bit_length()-1
    assert k >= 7 and 4*k == 2*n+4+2*(n%2) and k-1 <= 2*(k-4)
    assert (16*p**4)**2 <= 64*2**(2*(4*s+5))
    for u in range(1,80,2):
        for G in [3, 7, 15, 27, 49, 120, 255]:
            w = max(4*s+5, (u+G+9)//2)
            assert u+G+8 <= 2*w
            assert (6+2*w)*L <= max(8*s+16,u+G+15)*L
            cases += 1
print(cases, "scale and rounding checks")
