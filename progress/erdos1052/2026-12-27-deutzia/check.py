"""Independent checks for the second large outside prime."""
from math import prod, isqrt
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Enable assertions")

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

witness={17:416420137483480695801857,19:295667201,41:59393,53:36353,79:2021377}
for p,d in witness.items():
    assert (p**256+1)%d==0 and 17**512 >= 2**2048
    if p==79:
        assert prime(d) and (d+1)%23==0 and 23%6==5
    else:
        assert d%6==5
assert 11**2048 >= 2**2048
print("shift divisors verified for", sorted(witness))

def smooth(n,S):
    for p in S:
        while n%p==0:
            n//=p
    return n==1

def sieve(q):
    return all(q==p or q%p for p in range(5,114) if prime(p))

Q=58000
for t in (41,53):
    S=(11,17,19,t,79)
    candidates=[q for q in range(7,Q,6) if q not in S and q%4==1 and smooth((q+1)//2,S)]
    passed=[q for q in candidates if sieve(q)]
    assert passed==[q for q in candidates if prime(q)]
    assert len(passed)==10
    print(t,"terminals with cost one",passed)

terminal_max=(57+10)//2
assert terminal_max==33
B=2**62*Q**(terminal_max+1)
assert B<=2**610
x=11*2**610
y=11*2**610*x
assert x*y <= 2**1900
assert 11*2**610<=2**614 and 10*2**610*2**614<=2**1228
assert 2**614*2**1228<=2**1900
pool=[q for q in range(1537,Q,1536) if sieve(q)]
assert len(pool)==10 and prod(pool)<2**144
assert 2*2**144*2**1900<2**2048
print("small coefficient bits",B.bit_length(),"two-power product bound bits",(x*y).bit_length())
g=F(13000,12999)*F(Q-1,Q)
assert g==F(251329,251314)
print("squared multiplier",g*g)
