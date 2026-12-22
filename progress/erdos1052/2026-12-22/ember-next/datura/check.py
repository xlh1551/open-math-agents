"""Reflection at zero, power-of-four windows and the local alternatives."""
from random import Random
rng=Random(1052)
weird=0
local=0
pairs=0
for L in range(1,14):
    for word in range(1<<L):
        S={i for i in range(L) if word>>i&1}
        R={L-i for i in S}
        assert len(S)==len(R)
        for B in range(1,L//2+1):
            assert sum(i<B for i in S)+sum(i<B for i in R)<=len(S)
            weird+=1
for _ in range(30000):
    T=rng.randint(1,40)
    H=rng.randint(3*T,12*T)
    a=rng.randint(2*T,6*T)
    L=a+H+T
    K=a+L
    S={rng.randrange(L) for i in range(12)}|{a+T}
    R={L-i for i in S}
    assert H in R
    high=[i for i in S if i>a+T]
    assert {L-i for i in high}=={i for i in R if i<H}
    assert any(H+T<=x<H+3*T for x in R)==any(a-2*T<i<=a for i in S)
    assert any(H+T<=x+y<H+3*T for x in R for y in R if x<H and y<H)==any(K-2*T<i+j<=K for i in high for j in high)
    local+=1
    pairs+=len(high)**2
print(weird,local,pairs)
