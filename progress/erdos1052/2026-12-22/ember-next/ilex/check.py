"""Cross-check the walk, periods and final constants independently of Lean."""
from pathlib import Path
import re
from itertools import product
from math import isqrt, lcm

def walk(last, high):
    states = {(1,0)}
    largest = 1
    for i in range(2,last+1):
        nxt = set()
        for c,v in states:
            for x,y in product((0,1),repeat=2):
                C,V = 2*c+x, 2*v+y
                if not 2**i-1 <= C+V <= 2**i: continue
                if C%15 not in (0,1,3,7) or V%15 not in (0,1,3,7): continue
                if not all((C+1)%p for p in high): continue
                if not all((V+1)%p for p in (11,13)): continue
                nxt.add((C,V))
        states = nxt
        largest = max(largest,len(states))
    assert states == {(2**last-1,0),(2**last-1,1)}
    assert largest<=8
    print(last,largest)

walk(60,(11,13))
walk(528,(11,13,29,37))
assert all(pow(2,1260,p)==1 for p in (11,13,29,37))

K = 68049921139200
A = 132910002225
assert K==512*A and A%2==1
primes = (11,13,19,29,53,59,67,83,101,107,139,149,163,173,179,197,
          227,269,293,317,347,373,389,419,443,467,509)
T = 1
for p in primes:
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert pow(2,p-1,p)==1 and all(pow(2,j,p)!=1 for j in range(1,p-1))
    assert {pow(2,j,p) for j in range(p-1)} == set(range(1,p))
    T = lcm(T,p-1)
    if p in (59,197,509):
        k = T.bit_length()-1
        print(p,T,k,A*2**k,2*A*2**k+14)

assert T==2528760948139150268710991174144187693300
assert A*2**130==180907720578360790312020801119059258081204921958400
for D in range(2,100):
    x = 2**D
    for X,Y,i in [(x,1,2*D-1),(1,x,2*D-2),(x,x,D-1)]:
        y = 2**i
        assert (y*(X+1)-2*y*X*Y-1)%(x+1)==0

many=Path('IlexMany.lean').read_text()
assert tuple(map(int,re.findall(r'ile_divisor \(p:=(\d+)\)',many)))==primes
assert str(T)+'∣b' in many
J=A*2**130
assert 2**130<=T<2**131
bound=Path('IlexBound.lean').read_text()
assert str(J)+'∣a' in bound and 'bayHeight d%'+str(J)+'=1' in bound
assert str(2*J+11)+'+t≤Nat.log 2 e' in bound
assert str(2*J+14)+'≤Nat.log 2 e' in bound
assert str(4*J+28)+'+2*e≤2*Nat.log 2 e+r' in bound
for gap,t in ((0,3),(8,7),(10,8),(16,11),(18,12)):
    assert 2*J+11+t==2*J+14+gap//2
print('Verified 27 periods, combined modulus and five gap bounds')
