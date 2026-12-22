"""Stress the integer rounding in the one-ended estimate."""
from math import isqrt
from collections import Counter
tests=Counter()
def log(x):return x.bit_length()-1
for s in range(19,8193):
    t=log(s)
    J=t//2+1
    a=(s-12)//4
    if a>0:
        assert 7*((a+2)//2)<=4**J
        tests['slots']+=1
    for g in {3, s-12, (s-12)//2, 1<<log(s-12)}:
        a=max(0,(s-11-log(g)+3)//4)
        den=2*(J+2)
        r=(a*a+den-1)//den
        assert s<=11+log(g)+4*isqrt(den*r)
        if r:
            assert s>11+log(g)+4*isqrt(den*(r-1))
        if s>=128:
            assert 8*(J+2)<=7*t
            assert 32*(13+t)<=5*s
            assert s*s<=40*t*r
            tests['large']+=1
        tests['rounding']+=1
print(dict(tests))
