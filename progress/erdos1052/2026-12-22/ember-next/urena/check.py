"""Test the effect of a tiny positive correction by exact square roots."""
from collections import Counter
from math import isqrt
stats=Counter()
for w in range(1,16):
    W=2**w
    X=2**(2*w+12)
    P=X*X
    for q in range(W+1,4*W,2):
        D=isqrt((q*P-1)//W)
        E=q*P-W*D*D
        assert X<=D<2*X and 0<E and E*2**(w+6)<P
        for a in range(w+3):
            R=2**a
            A=2*R-1
            gap=R*D-A*X
            if gap<0:
                break
            assert A*A*W < R*R*q
            assert R*(4*W-q) < 4*W
            if (4*W-q)**2<=4*W:
                continue
            assert 2*a<w+2
            C=2 if 2*a>w else 1
            U=C*A*A*W//(R*R)
            assert U*R*R==C*A*A*W and U<C*q
            assert gap
            b=(X//gap).bit_length()-1
            assert (2**b)*gap<=X and 2**(a+b)*(C*q-U)<=4*C*W
            stats["doubled" if C==2 else "standard"]+=1
            if a==0 and b>=1:
                assert 2**(b+1)*(q-W)<=5*W
                stats["bottom"]+=1
assert all(stats[k] for k in ("doubled","standard","bottom"))
print(dict(stats))
