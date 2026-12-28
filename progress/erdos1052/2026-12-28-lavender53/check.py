"""Direct rational checks for the two scale factors and the small exceptional shifts."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")

def prime(n):
    return n > 1 and all(n % d for d in range(2,isqrt(n)+1))

for b in (1,0):
    pair = F(31*61,32*62)**b
    u = F(128,121)**b
    cap = F(2,3)*(1+F(1,2**30))*(1+F(1,11**(6-4*b)))*(1+F(1,17**8))**4
    scale = pair*F(2,3)*u
    assert scale == F(2,3)*F(122,121)**b
    assert scale*(1+F(1,2**500)) <= cap
    reserve = 5+11+6*b
    assert reserve == (22 if b else 16)
    assert 61 < 2**6 <= 2**23 and F(1)-F(11,2**23) > 0
    print("low" if b else "high","scale",scale,"reserve",reserve)
skip = (241,967,3343,4597,4663,5323,13903)
assert all(prime(q) and q%6==1 and (q+1)%11==0 for q in skip)
assert not set(skip).intersection({43,373,31,61})
print("Excluded shifts at 11",*skip)
for p in (43,373):
    factors = [q for q in range(2,p+2) if (p+1)%q == 0 and prime(q)]
    assert prime(p) and (p+1)%11 == 0 and (p+1)%121 != 0
    assert not any(q%6 == 1 for q in factors)
    print("Prime divisors of",p+1,*factors)
