"""Construct residues with the terminal product and test the norm at the next bit."""
from random import Random
rng=Random(145003)
seen=[0,0]
boundary=0
for _ in range(40000):
    l=rng.randrange(3,70)
    m=l+rng.randrange(0,30)
    v=l+rng.randrange(1,40)
    u=2*m+v
    N=rng.randrange(4,2000)
    d=1+2**l*rng.randrange(1,10000,2)
    q=pow(d,-1,2**u)
    side=rng.randrange(2)
    w=m if side==0 else u-m
    X=(-pow(d,N,2**w))%2**w
    Y=(-pow(X,-1,2**m))%2**m
    a,b=(X,Y) if side==0 else (Y,X)
    assert (a*b+1)%2**m==0
    assert (X+1)%2**l==0 and (Y-1)%2**l==0
    assert (b*b-1)%2**(l+1)==0
    # Choose T by the norm congruence. Only the cut of the product is used.
    T=(d*(2**v*a*a+b*b))%2**u
    assert (q*T-2**v*a*a-b*b)%2**u==0
    assert T%2**(l+1)==d%2**(l+1)==1+2**l
    seen[side]+=1
    boundary+=int(m==l)
print('orientations',seen,'equality at m=l',boundary)
