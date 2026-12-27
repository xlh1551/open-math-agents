"""Cross-check exact integer pruning against exhaustive subset search."""
from fractions import Fraction as Q
from random import Random
from math import prod
from itertools import product
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError('Run without -O')
src = Path(__file__).with_name('GeraniumRows.lean').read_text()
names = re.findall(r'^  (\w+) : ℕ$',src,re.M)
assert names == 'w wd p q r s t c cd z zd a0 ad0 l0 ld0 u0 ud0 a1 ad1 l1 ld1 u1 ud1 a2 ad2 l2 ld2 u2 ud2'.split()
rng=Random(77104)
tau=(Q(1000045,10**6),Q(1000040,10**6))
def rep(x):
    scale=rng.randint(1,500)
    return x.numerator*scale,x.denominator*scale
def mul(a,b):
    return a[0]*b[0],a[1]*b[1]
def fails(a,b=(1,1)):
    return a[0]*b[1]>b[0]*a[1]
def row(i):
    R=V[i:]
    def low(f):
        return prod((min(Q(1),f(q)) for q in R),start=Q(1))
    w,h,a=V[i]
    data=[*rep(w),*h]
    for j in range(2):
        data.extend(rep(low(lambda q:q[2][0]*tau[j]**q[1][j+3]/q[0])))
    for j in range(3):
        data.extend([*rep(a[j]),*rep(low(lambda q:q[2][j])),*rep(low(lambda q:q[2][j]/q[0]))])
    assert len(data)==29
    return data
def run(i,o,b,h):
    if fails(o): return True
    if i==len(rows): return any(fails(t) for t in b)
    r=rows[i]
    for j in range(3):
        k=11+6*j
        if fails(mul(b[j],r[k+2:k+4])) or fails(mul(mul(o,b[j]),r[k+4:k+6])):return True
    for j in range(2):
        k=7+2*j
        if fails(mul(mul(o,b[0]),r[k:k+2]),((1000045-5*j)**h[3+j],10**(6*h[3+j]))):return True
    if not run(i+1,o,b,h):return False
    h1=[x-y for x,y in zip(h,r[2:7])]
    return min(h1)<0 or run(i+1,mul(o,(r[1],r[0])),[mul(b[j],r[11+6*j:13+6*j]) for j in range(3)],h1)

def feasible(S):
    if any(sum(V[q][1][j] for q in S)>h[j] for j in range(5)):return False
    if o>prod(V[q][0] for q in S):return False
    return all(b[j]*prod(V[q][2][j] for q in S)<=1 for j in range(3))

passed=total=0
for n in range(9):
    for _ in range(18):
        V=[(Q(rng.randint(970000,1000000),10**6),[rng.randint(0,1) for _ in range(5)],
             [Q(rng.randint(954000,1005000),10**6) for _ in range(3)]) for _ in range(n)]
        rows=[row(i) for i in range(n)]
        h=[rng.randrange(5) for i in range(5)]
        o=Q(rng.randrange(900,1010),1000)
        b=[Q(rng.randrange(980,1060),1000) for i in range(3)]
        ok=any(feasible([i for i,x in enumerate(A) if x]) for A in product((0,1),repeat=n))
        assert ok != run(0,rep(o),list(map(rep,b)),h)
        total+=1
        passed+=ok
assert 0<passed<total
print(total,'synthetic searches,',passed,'feasible,',total-passed,'rejected, matching exhaustive enumeration')
