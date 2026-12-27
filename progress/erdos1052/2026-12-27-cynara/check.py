"""Exact integer and rational checks for the extra outside prime."""
from math import prod,lcm,isqrt
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Enable assertions")
def prime(n):
    return n >= 2 and all(n%p for p in range(2,isqrt(n)+1))

Q=58000
assert lcm(6,512)==1536 and Q<2**18
P=[d for d in range(5,114) if prime(d)]
pool=[q for q in range(2,Q) if q%6==q%512==1 and all(q%p for p in P)]
assert pool==[7681,10753,12289,15361,18433,23041,26113,32257,39937,50689]
assert all(q in pool for q in range(1537,Q,1536) if prime(q))
assert prod(pool)<2**144
assert 2*prod(pool)*2**900 < 2**1045 < min(17**256,11**512)
print("small candidates",len(pool),"product",prod(pool))
for b in (False,True):
    reserve=15 if b else 10
    factor=11**2*31*61 if b else 1
    count=8 if b else 10
    largest=0
    for m in range(reserve,63):
        places=m-reserve
        B=2**m*factor*Q**places
        assert B<=2**894 and count*B<2**900
        largest=max(largest,B)
    print("reserve",reserve,"maximal bit length of bound",largest.bit_length())
assert 10*2**894<2**900
lam=F(13000,12999)
g=lam*F(Q-1,Q)
assert g==F(251329,251314)>1
assert g < lam*F(Q,Q+1) < lam
print("gain",g)
