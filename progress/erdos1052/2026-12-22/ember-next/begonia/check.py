"""Sample the four size comparisons and the two cleared residues."""
from random import Random
rng=Random(617)
counts=[0,0,0,0]
for _ in range(100000):
    g=rng.randrange(3,50,2)
    u=rng.randrange(601,20000,2)
    p=rng.randrange(1,50)
    N=rng.randrange(1,2*u//g+1)
    r=rng.randrange(0,N*(g-2)//2+1)
    V=N*g-2*r
    m=rng.randrange(0,u//2+1)
    t=rng.randrange((u+3)//4,u//2+1)
    right=rng.randrange(2)
    w=u-m if right else m
    e=2*N*u+2*w-u
    fourA=2*m+2*V+(g if right else -g)-u
    if m>=V or fourA<4 or 4*min(t,m)>fourA+4*N*p:continue
    counts[2*right+(t<m)]+=1
    assert u*u+4*u*r<e*(g+p)+u*max(g,p)
for _ in range(10000):
    t=rng.randrange(1,80)
    m=rng.randrange(1,80)
    z=rng.randrange(3,255,2)
    B=rng.randrange(1,z,2)
    N=rng.randrange(1,50)
    d=z*pow(B,-1,1<<t)%(1<<t)
    mod=1<<min(t,m)
    X=-pow(d,N,mod)%mod
    Y=-pow(X,-1,mod)%mod
    assert (X*B**N+z**N)%mod==0 and (Y*z**N-B**N)%mod==0
    assert min(t,m)<=min(X.bit_length(),Y.bit_length())+N*z.bit_length()
print('left short, left long, right short, right long (m relative to t)',counts)
print('cleared residue tests 10000')
