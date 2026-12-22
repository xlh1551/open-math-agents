from random import Random
from math import prod,lcm
rng=Random(998712)
stats=[0,0,0]
for _ in range(5000):
    seg=[]
    x=L=0
    for j in range(1+rng.randrange(12)):
        v=rng.randrange(1,48)
        q=rng.randrange(1,23)
        seed=rng.getrandbits(q)
        y=sum((seed>>(i%q)&1)<<i for i in range(v))
        seg.append((L,v,q))
        x+=y<<L
        L+=v
        stats[1]+=1
        stats[2]+=(q>v)
    x+=rng.getrandbits(17)<<L
    qs=[(1<<q)-1 for a,v,q in seg]
    for W in (prod(qs),lcm(*qs)):
        assert W%2==1 and 1<=W<=1<<sum(q for a,v,q in seg)
        Z=0
        for a,v,q in seg:
            Q=(1<<q)-1
            A=((x>>a)&Q)*(W//Q)
            B=(x>>a)% (1<<v)
            F,rem=divmod(W*B+A,1<<v)
            assert rem==0 and 0<=A<=W and 0<=F<=W
            if a==0:
                C=-A
                Z=C
            else:
                assert abs(last-A)<=W
                Z+=(last-A)<<a
            last=F
            assert W*(x%(1<<(a+v)))==Z+(F<<(a+v))
        assert (W*x-Z)%(1<<L)==0
        for u in (0,1):
            D=(1<<(L+21))-x-u
            assert (W*D+Z+W*u)%(1<<L)==0 and abs(-C-W*u)<=W
        stats[0]+=1
print(stats)
