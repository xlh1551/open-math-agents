"""Check the growth comparison and the direct implication for both orders of p,g."""
from random import Random
for s in range(19,4097):
    assert (2*s+1)*(4*s+1)*s<1<<s
rng=Random(12379)
counts=[0,0]
for _ in range(40000):
    g=rng.randrange(3,200)
    p=rng.randrange(1,201)
    N=g+rng.randrange(1,200)
    u=rng.randrange(1,1000000)
    w=rng.randrange(u)
    e=2*N*u+2*w-u
    assert 2*u*g<e
    assert 3*(e*(g+p)+u*max(g,p)) <= (3*e+u)*g+4*u*(2*N+1)*p
    counts[p>g]+=1
print('growth indices 4078, comparisons by p>g',counts)
