"""Reconstruct the paired 61-bit walk and verify the periods in JuncusOrders."""
from itertools import product
from math import isqrt,lcm
from pathlib import Path
import re

digits={0,1,3,7}
states={(0,0)}
for i in range(1,62):
    children=set()
    for c,v in states:
        for x,y in product((0,1),repeat=2):
            u,w=2*c+x,2*v+y
            if not 2**i-1<=u+w<=2**i:
                continue
            if {u%15,w%15}<=digits and all((u+1)%p and (w+1)%p for p in (11,13)):
                children.add((u,w))
    states=children
    if i==60:
        print('States at depth 60',len(states))
        assert len(states)>2
assert len(states)==6
assert {(c//2,v//2) for c,v in states}=={(0,2**60-1),(2**60-1,0)}
assert all((2**60-1)%p==0 for p in (11,13,15))
print('Six states at 61 bits give precisely two 60-bit prefixes')
text=Path('JuncusOrders.lean').read_text()
primes=list(map(int,re.findall(r':= get (\d+) ',text)))
assert len(set(primes))==len(primes)==27 and max(primes)==509
assert {19,29}<=set(primes) and lcm(60,18,28)==1260
for p in primes:
    assert p>2 and all(p%j for j in range(2,isqrt(p)+1))
    assert pow(2,p-1,p)==1
    assert {pow(2,j,p) for j in range(p-1)}==set(range(1,p))
T=lcm(*(p-1 for p in primes))
assert T==2528760948139150268710991174144187693300 and str(T)+'∣n' in text
print('Checked',len(primes),'periods and lcm',T)
