"""Test endpoint rounding, prefixes and the odd cofactor obstruction."""
from random import Random
rng=Random(1207)
cuts=excluded=rounded=0
for _ in range(20000):
    L=rng.randrange(5,129)
    k=rng.randrange(5,120)
    X=2**L
    K=2**k
    h=rng.randrange(3,200)
    D=2*X-rng.randrange(1,max(2,X>>rng.randrange(L)))
    d=2**(L+h)-D
    q=K*D*D//(4*X*X)+1
    a=rng.randrange(0,L+1)
    if 2**a*(2*X-D)>=X:
        if q==K:
            excluded+=1  # the hypothesis q<K is necessary here
            continue
        assert q<K and 2**(a+1)*(K-q)>=K
        rounded+=1
    else:
        for i in range(a+1):
            assert (d-1)//2**(L-i)==2**i*(2**h-2)
            cuts+=1
print('cut equalities',cuts,'rounding',rounded,'outside cap',excluded)
factors=0
for h in range(3,3000):
    t=1
    while (h-1)%(2*t)==0:t*=2
    if t+2>h:continue
    p=2**t+1
    label=2**(2*t-2)*(2**h-2)+1
    assert 1<p<label and label%p==0
    factors+=1
print('proper factors',factors)
