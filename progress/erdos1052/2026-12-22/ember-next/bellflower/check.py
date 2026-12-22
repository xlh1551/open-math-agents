"""Numerical tests of the square interval and signed estimates."""
from math import isqrt
if not __debug__:
    raise SystemExit("Enable assertions")

roots = prefixes = 0
for k in range(1,13):
    U = 2**k
    m = 2*k+1
    for T in range(U//2,U):
        q = 1+2*T*T
        assert 2**(m-2) < q < 2**m
        assert (4*U*T+1)**2 + 1 <= 8*q*U**2 < (4*U*T+2)**2
        roots += 1
        for u in (1,5,17,53):
            i = 4*k+10
            j = u+2*i+2*k+3
            B,Z = 2**u,2**i
            # At both extreme errors, find the largest integral D
            # satisfying B*D^2+error <= q*2^j.
            for error in (0,B*Z*Z-1):
                D = isqrt((q*2**j-error)//B)
                assert (4*U*T+1)*Z < D < (4*U*T+2)*Z
                d = 2**j-D
                prefix = (d-1)//Z
                assert prefix+2+4*U*T == 2**(j-i) and prefix%2 == 0
                if T%3 == 0:
                    assert prefix%3 == 2
                prefixes += 1

near = far = 0
for v in range(0,65):
    Y = 2**v
    B = 2*Y**2
    tests = set(range(-2048,2049))
    for sign in (-1,1):
        tests.update(sign*(Y//18+a) for a in range(-4,5))
    for R in tests-{0}:
        Q = 1+2*(Y-R)**2
        if Y >= 18*abs(R):
            assert 3*B+4 <= 4*Q and 8*Q <= 9*B
            near += 1
        else:
            assert B < 648*R**2 and Q < 723*R**2 and 16*Q**2 < 2**23*R**4
            far += 1

# A composite exponent outside the old cutoff and at the width endpoint.
e = 10369*54547
assert e == 565597843 and e%6 == 1
s = e.bit_length()-1
j = 282798907
u = e-2*j
R = pow(2,e//2,e)-e
assert R == -343 and s == u == 29
assert 180 < abs(R) <= 2**9 and 2**u > 648*R**2 and u > 2*9+9
print("Square comparisons and prefix positions",roots,prefixes)
print("Large and small Y cases",near,far)
print("Composite example e, j, u, R",e,j,u,R)
