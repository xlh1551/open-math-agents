"""Construct solutions modulo P^4 for the two final residue equations."""
from random import Random
rng=Random(347)
counts=[0,0]
for _ in range(640):
    B=rng.randrange(1,9)
    N=rng.randrange(1,(1<<B)+1)
    m=7*B+rng.randrange(13,23)
    H=1<<m
    P=1<<(m-B)
    p=P**4
    L=2*N+1
    v=(N&-N).bit_length()-1
    d=1
    for i in range(m,4*(m-B)):
        mod=2<<i
        if (pow(d,N,mod)+H*pow(d,L,mod)-1)%mod:
            d+=1<<(i-v)
    T=pow(d,L,p)
    b=H*T-1
    assert d%8==1 and (d-1)%P==0
    assert (pow(d,N,p)+H*T-1)%p==0
    assert (d*b*b-T)%p==0 and T%2==1
    counts[N%2]+=1
print("outer lifts (even, odd)",counts)
