from math import isqrt
from random import Random
rng=Random(31027)
stats=[0,0,0]
def log(x):return max(0,x.bit_length()-1)
for s in [*range(128,65536),*(2**t+d for t in range(16,81) for d in [-1,0,1])]:
    t=log(s)
    slots=t//2+3
    # Lowest feasible A and r from the logarithmic inequality for v = 0.
    A=(s-15-log(s-12)+3)//4
    r=(A*A+slots-1)//slots
    assert 15+log(s-12)+4*isqrt(slots*r)>=s
    assert 15+log(s-12)+4*isqrt(slots*(r-1))<s
    assert s*s<=20*t*r
    stats[0]+=1
for _ in range(20000):
    s=rng.randrange(20,1025)
    e=(1<<s)+rng.getrandbits(s)
    v=rng.randrange(s+3)
    g=rng.randint(3,s-12)
    p=isqrt(e<<v)
    R0=isqrt((16*e*g-1)//9)
    R=R0+2*p
    L=(4*e+16)//17
    assert 9*R*R<16*e*(g<<(v+2))
    assert log(g<<(v+2))==log(g)+v+2
    A=max(0,(s-16-v-log(g))//4)
    if 15+v+log(g)+4*A<s:
        assert 14*R*4**A<=L
        assert 7*((A+2)//2)<=4**(log(s)//2+1)
        stats[1]+=1
    stats[2]+=1
print(stats)
