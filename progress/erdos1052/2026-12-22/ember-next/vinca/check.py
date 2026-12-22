"""Check the elimination modulo 2^i with both signs and an odd x/2^l."""
from random import Random
rng = Random(1067)
seen = [0,0]
for _ in range(30000):
    l = rng.randrange(3,60)
    i = rng.randrange(l+1,2*l+1)
    p,Z = 1<<i,1<<l
    N = rng.randrange(1,2000)
    sign = rng.choice((-1,1))
    x = -Z*pow(1+2*sign*N,-1,p)%p
    assert x% (2*Z)==Z
    X = -pow(1+x,N,p)%p
    Y = -pow(X,-1,p)%p
    a,b = (X,Y) if sign<0 else (Y,X)
    assert (a-sign+N*x)%p==0 and (b+sign+N*x)%p==0
    assert ((1+x)*(Z*a*a+b*b)-1)%p==0
    assert ((2*N+sign)*(a-sign)-sign*N*Z)%p==0
    assert (2*N+sign)*(a+1)+N*Z>=p
    seen[sign>0]+=1
print("central residues by orientation",seen)
