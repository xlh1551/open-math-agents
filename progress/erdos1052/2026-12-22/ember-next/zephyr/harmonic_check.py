"""Small exact tests of the two harmonic inequalities in NEXT.md."""
from fractions import Fraction as Q
from math import gcd, isqrt
from functools import cache

@cache
def squarefree(x):
    return all(x%(i*i) for i in range(2,isqrt(x)+1))

@cache
def sigma(x):
    return sum(Q(1,i) for i in range(1,x+1) if x%i==0)

@cache
def divisors(x):
    count=0
    for i in range(1,isqrt(x)+1):
        if x%i==0:
            count+=1 if x==i*i else 2
    return count

if not __debug__:
    raise SystemExit("Enable assertions")

cases=0
for r in range(1,8):
    X=2**r
    T=sum(Q(1,i*i) for i in range(1,X+1))
    L=sum(Q(1,i) for i in range(1,X+1))
    assert L>=Q(r,2) and T<=2
    for R in [1,2,3,4,5,6,12,30,42,66,90,102,210,2310]:
        A=sum(Q(1,i) for i in range(1,X+1) if squarefree(i) and gcd(i,R)==1)
        H=sum(Q(divisors(i),i) for i in range(1,X*X+1) if squarefree(i) and gcd(i,R)==1)
        assert L<=T*sigma(R)*A and A*A<=T*H
        assert r*r<=32*sigma(R)**2*H
        cases+=1
print("Exploratory squarefree harmonic comparisons",cases)
