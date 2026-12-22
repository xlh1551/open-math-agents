"""Test the reverse congruence and the numerical bound on all admissible savings."""
from random import Random
rng=Random(909771)
for _ in range(20000):
    u=rng.randrange(7,200,2)
    w=rng.randrange(u)
    n=rng.randrange(3,250)
    d=rng.randrange(1,2**u,8)
    q=pow(d,-1,2**u)
    y=-pow(q,-n,2**u)+rng.randrange(-50,50)*2**u
    X=(d*y)%(2**w)+rng.randrange(1,50)*2**w
    assert (q**n*y+1)%2**u==0
    assert (q*X-y)%2**w==0
    assert (X+pow(d,n+1,2**w))%2**w==0
print('reverse trials',20000)
for _ in range(12000):
    g=rng.randrange(3,30,2)
    u=rng.randrange(2*g+1,160,2)
    k=(u+g)//2
    n=rng.randrange(1,220)
    q=rng.randrange(1,2**k)
    if q*q<=4*2**u:q=2**k-1
    assert q*q>4*2**u
    for P,Q in ((2**g,2**g-1),(2**k,q)):
        assert P**2<=2**(g-2)*Q**2
        r=(P**(n-1)//Q**(n-1)).bit_length()-1
        assert 2**r*Q**(n-1)<=P**(n-1)<2**(r+1)*Q**(n-1)
        assert 2*(n+1)+2*r<=(n+1)*g
print('maximal savings',24000)
