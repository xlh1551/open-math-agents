"""Check the mixed cutoff price and the cost-thirteen enumeration independently."""
from fractions import Fraction as Q
from math import comb
if not __debug__: raise SystemExit("enable assertions")
def fits(h,k):
    return (5+k)**16<=2**70 and (70+16*h)*2**k<=16*1564160
assert 3*79**14<2*2**89
assert 2**88*786432**73<=2**1518 and fits(1518,10)
assert fits(88+39*74,9)
ratio=Q(786432,786433)*Q(2**39,2**39+1)**10
discount=1-Q(11,2**23)
assert ratio>discount
print('Cap 88. Eleven at 786432 including ten at 2^39.')
print('Price margin',ratio-discount)
triples={(p,q,r)for p in range(14) for q in range(14-p) for r in range(14-p-q)}
indices={196*p+14*q+r for p,q,r in triples}
assert len(indices)==len(triples)==comb(16,3)
assert {(i//196,i//14%14,i%14)for i in indices}==triples
vectors={(p,q,r,s,13-p-q-r-s)for p,q,r in triples for s in range(14-p-q-r)}
assert len(vectors)==comb(17,4)==2380 and all(min(x)>=0 and sum(x)==13 for x in vectors)
print(len(indices),'indices and',len(vectors),'cost-thirteen vectors')
