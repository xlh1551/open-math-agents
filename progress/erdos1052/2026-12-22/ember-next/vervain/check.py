"""Finite boundary tests for the estimates in Vervain. No forest search."""
from math import isqrt

if not __debug__:
    raise SystemExit("Use Python with assertions enabled")

cutoffs = 0
for k in range(2, 257):
    for r in range(7, 97):
        for t in (8*k*r, 8*k*r + 1, 8*k*(r+1) - 1):
            b = t//(8*k) + 1
            assert t >= 56*k and b >= 8
            assert t < 8*k*b and t//4 + (8 + 4*b)*k <= t
            assert t.bit_length() <= t//4
            cutoffs += 1
print("Dyadic boundary cases", cutoffs)

# Test the width and height inequalities at the largest permitted G
# and the smallest candidate widths. Rounding here only weakens the hypotheses.
highs = 0
for e in range(385, 1000000, 2):
    gap = e//128
    u = isqrt(2*e*gap-1)
    assert 8*u < e
    min_j = (e-u+1)//2
    min_h = (e+4-gap+3)//4
    assert max(0, e-2*min_j)+4 <= min_h
    assert 5*min_h >= e+7 and 13*min_h >= 3*e+40
    highs += 1
print("High-forest numerical checks", highs)

# The two sign choices apply to abstract square data. These are algebraic
# examples only, with no claim that they satisfy the NettleForest conditions.
cases = 0
for p in range(3, 32, 2):
    for v in range(1, 16, 2):
        e = p*v
        U = 2**v+1
        total = 2**e+1
        assert total % U == 0 and U % 3 == 0
        for u in (1, 3, 5, 7):
            B = 2**u
            H = 2**((e+u)//2)
            for d in (U, total//U):
                P = B
                Y = total//d-H
                q = Y + P*d - H
                x = 2*Y-q
                assert H*H == B * (total-1)
                assert P*d*(H+Y) == H*H+B
                assert x*x + 4*B == 4*q*H + q*q
                assert 2*P*d+x == 2*H+q
                sign = -1 if d == U else 1
                assert (sign*x+q+2*H) % U == 0
                cases += 1
print("Signed algebraic examples", cases)

# Nonvacuity of a proposed extension in NEXT.md. This example lies outside
# the current VervainAdmissible hypotheses. It is not a height failure.
e, p, m = 313649, 7, 347
assert e % p == 0 and all(e % i for i in range(2, p))
v = e // p
labels = [6 * 2**i + 1 for i in range(21)]
assert all(x > 1 and x % 3 == 1 for x in labels)
assert labels[0] + 1 == 2**3
assert all(y + 1 == 2*x for x, y in zip(labels, labels[1:]))
d = labels[-1]
assert d == m * 18131 and labels[3] == 7**2
T = 2**v
U = T+1
Q = sum((-T)**i for i in range(p))
assert Q * U == 2**e + 1 and (2**e + 1) % d == 0
assert T % d == 718636 and Q % d == 507668
assert d % U and Q % d and (m*Q) % d == 0
assert m <= 2**9 and 16*9**2 <= e
assert 4*3+e.bit_length()-1 <= e+15
print("Scaled positive sign example verified", e, d, m)
