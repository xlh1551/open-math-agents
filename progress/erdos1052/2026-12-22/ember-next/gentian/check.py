from math import isqrt
stats=[0,0]
for s in [*range(128,65536),*(2**t+d for t in range(16,81) for d in [-1,0,1])]:
    t=s.bit_length()-1
    m=(s*s-1)//(32*t)
    v=4*t-8
    assert 64*(m+1)<=s*s
    assert (m+1)**2<=1<<v
    A=isqrt((t//2+3)*m)
    assert 7+5*t+4*A<s
    assert s>=3*(7+5*t)
    assert 8*(t//2+3)<=7*t
    stats[0]+=1
    if s<=2048:
        for e in (1<<s,(1<<(s+1))-1):
            p=isqrt(e)
            assert ((m+1)*p)**2<=e<<v
            stats[1]+=1
print(stats)
