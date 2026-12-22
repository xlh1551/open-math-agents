"""Independent finite tests for the Poppy arithmetic. No Lean dependency."""
from math import isqrt

assert 5*265707*16**4 <= 2**22*13**4
assert 8*13+16 <= 8*16
assert 16**10 <= 13**10*2**3
assert 16**237 <= 13**237*2**71
assert 29*711 == 20619
rows = [(1,1,0,1,10,3), (1,5,2,1,10,9), (2,11,9,4,40,39),
        (5,28,23,10,100,99), (3,17,7,3,711,710)]
windows = 0
for a,b,c,d,r,v in rows:
    for t in range(1000):
        A = c*t//d
        assert 2**v * 13**r >= 16**r
        if r == 711:
            assert 71*3*(t+A) <= v*t
        else:
            assert 3*(r//10)*(t+A) <= v*t
        # For s<=t, maximal m-s occurs at s=t.
        assert ((a+b)*t)//(2*a) <= t+A
        windows += 1

gaps = 0
for x in range(1,256,2):
    for m in range(2,12):
        H = 2**(2*m)
        for r in range(5):
            K = 2**r
            X = x+2*K*H
            Q = 2**m-1
            for u in range(2*m-2):
                B = 4*2**u
                for v in range(2*m-2):
                    C = 4*2**v
                    # Same odd q, distinct offsets and unscaled roots allowed.
                    L = K*K*B+Q*Q
                    R = K*K*Q*Q+C
                    assert max(L,R) < K*X
                    square = (K*X)**2+L-R
                    y = isqrt(square)
                    assert (y*y == square and y%2 == 1) == (r == 0 and u == v)
                    gaps += 1
print(f"{windows} exponent bounds and {gaps} square comparisons passed")
