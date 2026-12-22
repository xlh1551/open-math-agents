"""Check the reduction on scalar inequalities without assuming the terminal congruences."""
from random import Random
rng=Random(3273)
counts=[0,0]
for _ in range(300000):
    g=rng.randrange(5,120,2)
    N=rng.randrange(g+1,5*g+1)
    p=rng.randrange(1,5)
    J=(2*N+1)*p
    V=N*g-2*rng.randrange(N)
    u=rng.randrange(2*V+1,4*V,2)
    m=rng.randrange(max(1,u//4),V)
    right=rng.randrange(2)
    w=u-m if right else m
    t=rng.randrange(1,u//4+1)
    h=t-J
    fourA=2*m+2*V+(g if right else -g)-u
    if h<3 or fourA<4 or 4*min(t,m)>fourA+4*N*p:continue
    if 3*V*u+3*w*g>u*u+2*h*u+u*g:continue
    if 3<=m and 3*m+3<=u and 4*m>=2*V+fourA:continue
    assert J>2*g and 2*V+J<u and t<m
    assert u<=3*m+2 and 3*V<=u+2*h
    assert V-m+J<=min(t,u-2*m)
    counts[right]+=1
assert min(counts)>0
print("central rows by orientation",counts)
