"""Feasible scalar input tests. These examples need not be true terminal pairs."""
from random import Random
rng=Random(220911)
counts=[0,0]
for _ in range(100000):
    s0=rng.randrange(19,200)
    u=rng.randrange(2**(s0//2),2**(s0//2+1))*2+1
    g=rng.randrange(3,s0-12,2)
    n=rng.randrange(max(3,u//(3*g)),u//3)
    N=n+1
    w=rng.randrange(u)
    e=2*(n*u+w)+u
    s=e.bit_length()-1
    if s<19 or g+12>s:continue
    m=min(w,u-w)
    right=w>m
    l=(u+g-1)//4
    r=rng.randrange(0,N*(g-2)//2+1)
    V=N*g-2*r
    numerator=2*m+2*V+(g if right else -g)-u
    if numerator<4 or numerator%4 or V<=m:continue
    A=numerator//4
    if V<=A:continue
    if (3*e+u)*g>2*u*u+4*u*l+12*u*r:continue
    assert 3*V*u+3*w*g<=u*u+2*l*u+u*g
    assert 2*V*u+2*w*g<u*u+u*g
    assert 2*V<u+g and V+m<u and 4*A<3*m and A<m
    assert right or 4*A<2*m
    assert 45*s<u and 3*e<2*u*u and N<=2**s
    counts[int(right)]+=1
assert min(counts)>0
print('left and right scalar trials',counts)
