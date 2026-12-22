"""Test the effect of a tiny positive correction by exact square roots."""
from collections import Counter
from math import isqrt
stats=Counter()
for w in range(1,18):
    W=2**w
    X=2**(2*w+12)
    P=X*X
    for q in range(W+1,4*W,2):
        D=isqrt((q*P-1)//W)
        E=q*P-W*D*D
        assert X<=D<2*X and 0<E and E*2**(w+6)<P
        if (q-W)**2 <= W or (4*W-q)**2 <= 4*W:
            continue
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
            if a==0:
                assert 2*b<=w+2
            elif w==2*a-1:
                if 2*q-U==1:
                    V=A*2**(21+a+1)-2*q-U
                    assert V%15
                    stats["edge one"]+=1
                else:
                    assert b<=a
                    stats["half"]+=1
            elif w==2*a:
                assert b<=a+1
                stats["edge"]+=1
            elif a==1:
                if (4*q-9*W)**2>36*W:
                    assert 2*b<=w
                    stats["first"]+=1
            elif a==2:
                if 16*(q-U)**2>q+U:
                    assert 2*b<=w+1
                    stats["second"]+=1
            elif 2*b>w+2:
                assert 2**(2*a+2)*(q-U)**2 < 2*(q+U)
                stats["long"]+=1
                if q%15 and not (a%2) and (q-3*W)%15==0:
                    assert a>=4
                    stats["exception"]+=1
assert all(stats[k] for k in ("first","second","bottom","edge one","half","edge","long","exception"))
print(dict(stats))
