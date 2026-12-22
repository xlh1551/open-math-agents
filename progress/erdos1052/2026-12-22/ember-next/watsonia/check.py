"""Check key steps in the outer range independently of Lean."""
from random import Random
rng=Random(2716)
for _ in range(25000):
    m=rng.randrange(3,96)
    H=1<<m
    T=rng.randrange(H+1,H**3,2)
    B=H*T-1
    v=rng.randrange(m+3,8*m)
    assert B%2==1 and (B**2+2**v)>T*H**3
    l=rng.randrange(m+1,m+24)
    N=rng.randrange(2,2000)
    d=1+(1<<l)*rng.randrange(1,10000,2)
    assert (pow(d,N,2*H)+H*T)%(2*H)==1+H
    A=rng.randrange(1,m)
    a=rng.randrange(1,1<<A)
    assert ((a+1)%(2<<A))!=0
    assert ((a-1)%(2<<A)==0)==(a==1)
print("outer size, parity and sign trials 25000")
