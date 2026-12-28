"""Check the finite coefficient inequalities and the dyadic cutoffs from the numerical inputs."""
from fractions import Fraction as F
from itertools import combinations
from math import prod, isqrt
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Enable assertions")

data = json.loads(Path(__file__).with_name('cost12-tables.json').read_text())
B = 10**6
C = dict(data['coefficients'])
S = (11,17,19,53,79)
assert len(C) == len(data['coefficients']) == 168
assert data['primary'] == [28,25,25,3,3]
assert len(data['outside']) == 183 and len(set(data['discount'])) == 27
assert len(set(data['keys'])) == 36 and len(set(data['lowkeys'])) == 29

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

def split(n):
    while n % 2 == 0:
        n //= 2
    v = []
    for p in S:
        t = 0
        while n % p == 0:
            t += 1
            n //= p
        v.append(t)
    return n, v

def y(p):
    return F(p*B - C.get(p,B), (p+1)*B)

def correction(p):
    return 1 - F(C[p],p*B)

for p, v in zip(data['keys'],data['charges'],strict=True):
    assert split(p+1) == (1,v)

multipliers = []
for k in range(2,2000,6):
    rem, v = split(k)
    if rem == 1:
        multipliers.append((k,prod(F(B+t,B)**e for t,e in zip(data['primary'],v))))
edges = 0
for p,c in C.items():
    assert prime(p) and p%6==1 and 1000 <= c <= B
    for k,a in multipliers:
        q = k*p - 1
        if prime(q):
            assert correction(p) <= a*y(q)
            edges += 1
pairs = 0
for p,q in combinations(sorted(p for p in C if p<1000),2):
    bound = (min(y(6277),1-F(1,2*p*q)) if (p,q)==(43,73) else 1-F(1,p*q))
    assert correction(p)*correction(q) <= bound
    pairs += 1
assert pairs == 300
print(len(C),"coefficients,",len(multipliers),"multipliers,",edges,"prime shifts,",pairs,"pairs")
for k in range(8,16):
    h = ((1564160*16 >> k)-70)//16
    assert (5+k)**16 <= 2**70
    assert (70+16*h)*2**k <= 16*1564160 < (70+16*(h+1))*2**k
    print("rank",k+1,"exponent",h)
