"""Check prefix periods and the obstruction for all small center positions."""
from collections import Counter
stats=Counter()
for l in range(1,11):
    for A in range(1,2**l):
        F,r=divmod(2**l-1,A)
        if r:
            continue
        for V in range(2*A+20):
            P=[(V<<i)//A for i in range(2*l+1)]
            assert any(p%2==0 for p in P[1:l+1])
            for i in range(l+1):
                assert P[i+l]-P[i]==(F*V<<i)
            if all(p%2 or p%15==0 for p in P):
                assert F*V%15==0
                stats["legal"]+=1
            stats["words"]+=1
for a in range(1,10):
    B=2**a
    A=2*B-1
    for w in range(2*a+1,2*a+14):
        W,T=2**w,2**(w-2*a)
        U=A*A*T
        for z in range(-129,130,2):
            q=U+z
            if not (W < q < 4*W) or q%15==0:
                continue
            V=A*2**(25+w+1-a)-q-U
            assert (V+q+T-4*W)%15==0
            if V%15==0:
                assert a%2==0 and (q-3*W)%15==0
                stats["exception"]+=1
            stats["centers"]+=1
print(dict(stats))
