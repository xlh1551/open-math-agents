from math import isqrt
from random import Random
rng=Random(22475)
cnt=[0,0,0]
for _ in range(100000):
    u,g=rng.randint(1,10000),rng.randint(3,50)
    e=max(1,(2*u*u-u*g)//(3*g)+1)+rng.randint(0,5*u)
    D=(3*e+2*u)*g-2*u*u
    assert D>u*g
    B=(D+u-1)//u
    if u<=2*g:
        assert e<4*B
        cnt[0]+=1
        continue
    k=(3*e+u//2)//u
    if u*abs(3*e-k*u)>=2*D:continue
    a=(k+2)*g-2*u
    b=3*e+2*B-k*u
    assert 0<a<2*B and 0<b<4*B
    assert (((a+2*u)//g-2)*u+b-2*B)//3==e
    cnt[1]+=1
for t in range(1,401):
    for N in (1<<t,(1<<(t+1))-1):
        B=1<<(t//6)
        M=isqrt(2*N*t)
        assert B**6<=N
        assert (4*B+8*B**2*t*M)**6<=(1<<27)*t**9*N**5
        cnt[2]+=1
print(cnt)
