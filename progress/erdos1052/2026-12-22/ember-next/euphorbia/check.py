"""Verify the two incompatible run tests for the binary prefix formulas."""
from collections import Counter

def valuation(x):
    assert x > 0
    return (x & -x).bit_length()-1

cases = Counter()
for v in range(4, 65, 4):
    V = 1 << v
    for L in range(v+1, 24*v, 4):
        a = L//v*v
        b = a+v
        C = 1 << a
        assert a < L < b
        for s in (1, 3, 5, 15, 17, 31, 33, 63):
            z = 1+V+(s << L)
            w = (z*z-1).bit_length()
            u = (3*w-5+3)//4
            assert 3*w <= 4*u+5 and w >= 2*L+1
            W = 1 << w
            Y = 62*W-z
            if (a//v)%2:
                H = (C+1)//(1+V)
                assert 2*H < C and (1+V)*H == C+1
                assert u >= L+1
                mod = 2 << L
                d = (H-C-(1 << L))%mod
                assert d*z%mod == 1
                D = d-1
                assert (D >> (a-1))%2 == 0
                length = valuation((D >> a)+1)
                assert length == L-a and length%4 != 0
                cases["odd"] += 1
            else:
                H = (C-1)//(1+V)
                A = C-H
                assert (1+V)*A == 1+(1 << b)
                assert u >= b+1 and b+1 <= w and 0 < A <= (1 << (L-1))
                mod = 2 << b
                d = (A+(1 << b)-(s << L))%mod
                assert d*z%mod == 1
                D = d-1
                x, y, T = D >> L, Y >> L, 1 << (b-L)
                assert (D >> (L-1))%2 == 0 and y%2 == 0
                assert (x+1-y-2-T)%(2*T) == 0
                assert (b-L)%4 == 3
                assert valuation(x+1)%4 != 0 or valuation(y+2)%4 != 1
                cases["even"] += 1
assert len(cases) == 2
print(dict(cases))
