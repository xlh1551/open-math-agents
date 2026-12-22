"""Exact arithmetic tests of prefix rounding and both phase formulas."""
from collections import Counter
from math import isqrt

counts = Counter()
phases = set()
for i in range(4):
    for r in [1,3]:
        for w,q in [(r+i+2,2**r*(2**i-1)**2+1),(i+2,(2**i-1)**2+2**r)]:
            assert q%15 not in (0,7,14) and q%5 and (q+12-3*2**w)%15
            phases.add(q%15)
assert phases == {1,2,3,4,6,8,9,11,12,13}
for w in range(3,18):
    W = 2**w
    for a in range(1,(w+1)//2+1):
        c = int(w+1==2*a)
        T = 2**(w+c-2*a)
        v = w+c+1-a
        for A in range(2**a,2**(a+1)):
            U = A*A*T
            for delta in (-9,-3,-1,0,1,3,9):
                q = (U>>c)+delta
                Q = q<<c
                if q<=W or q>=4*W or Q==U or not q%2:
                    continue
                H = Q+U
                V = A*2**(21+v)-H
                assert 2**(2*v)*q == 4*Q*T*W
                for L in range(1,w+c+4):
                    k = 2**L
                    if k*(Q-U)**2 >= 2*H:
                        break
                    B = k*H
                    t = (B-1)//A
                    assert (t*t)*W < 2**(2*(v+L))*q < ((t+1)**2)*W
                    assert t == isqrt(4*k*k*Q*T)
                    P = 2**(21+v+L)-t-1
                    assert P == k*V//A
                    assert P>>L == V//A and P>>(L//2) == 2**(L-L//2)*V//A
                    counts["above" if Q>U else "below"] += 1
                    counts["multiple"] += int(B%A==0)
                    counts["doubled"] += c
assert all(counts[k] for k in ("above","below","multiple","doubled"))
print(sorted(phases),dict(counts))
