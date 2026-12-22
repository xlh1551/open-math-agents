"""Check splitting at both cuts, modular squaring and separation of high pairs."""
from random import Random
rng=Random(1052)
stats=[0,0]
for _ in range(16000):
    T=rng.randrange(1,12)
    H=rng.randrange(3*T,10*T+1)
    a=rng.randrange(2*T,9*T+1)
    L=a+H+T
    K=L+a
    q,C,W,l=(rng.randrange(1,10) for _ in range(4))
    f={rng.randrange(0,L):rng.randrange(-7,8) for i in range(10)}
    f[a+T]=1
    low=[i for i in f if i<=a]
    mid=[i for i in f if a<i<=a+T]
    high=[i for i in f if i>a+T]
    def val(S):return sum(f[i]<<i for i in S)
    U,V,B=C+val(low),val(high),val(mid)
    X=C+val(f)+(rng.randint(-20,20)<<L)-B
    assert val(f)==U-C+V+B
    assert ((X-U)**2-V**2)%(1<<K)==0
    N=sum((f[i]*f[j])<<(i+j) for i in high for j in high if i+j<K)
    F=(X**2<<l)+W*q*X
    residue=(N<<l)+((U*(2*X-U))<<l)+W*q*X
    assert (F-residue)%(1<<K)==0
    stats[0]+=1
    if all(i<=a-2*T for i in low) and all(i+j<=K-2*T or i+j>=K for i in high for j in high):
        assert abs(N)<=len(high)**2*49*(1<<(K-2*T))
        stats[1]+=1
print(stats)
