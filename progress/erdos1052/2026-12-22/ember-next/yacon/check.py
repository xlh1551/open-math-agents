"""Exercise truncation and derivative identities on independent integer data."""
from random import Random
from collections import Counter

rng=Random(1052)
counts=Counter()
for trial in range(10000):
    T=rng.randrange(1,12)
    H=rng.randrange(3*T,40*T)
    k=H+3*T
    m=1<<k
    W=rng.choice([1,3,5,7])
    C=rng.randint(-5,5)
    A=sum(rng.randint(-3,3)<<rng.randrange(H) for _ in range(5))
    B=(2*rng.randint(-(1<<T),1<<T)+1)<<H
    D=(C+A+B)*pow(W,-1,m)%m
    Q=rng.randint(-12,12)
    l=rng.randrange(5)
    Y=(-((1<<l)*D**2+Q*D))%m
    def F(x):
        return (1<<l)*(C+x)**2+W*Q*(C+x)+W**2*Y
    assert F(A+B)%m==0
    assert ((2<<l)*B*W*D+F(A)+W*Q*B)%m==0
    eta=(2<<l)*D+Q
    delta=Q**2-(4<<l)*Y
    assert (eta**2-delta)%m==0
    assert (F(A)**2-(B*W)**2*delta)%(m<<H)==0
    counts['identity']+=1
    if Q%2:
        fact=B*W*eta-F(A)
        assert abs(fact)&-abs(fact)==2<<H
        counts['order']+=1
    for _ in range(8):
        i,j=rng.randrange(H),rng.randrange(H)
        if H+T<=i+j<k:
            counts['pair']+=1
        elif i+j>=k:
            assert (1<<(i+j))%m==0
            counts['high']+=1
        else:
            assert (1<<(i+j))<1<<(H+T)
            counts['low']+=1
print(dict(counts))
