"""Check the two ratios at both endpoints of the exponent range."""
from math import prod
from itertools import combinations_with_replacement
from fractions import Fraction

Q = 2**50+1
totals = [0, 0, 0]
for t in (41,53):
    S = (11,17,19,t,79)
    prices = sorted(prod(c) for c in combinations_with_replacement(S,3)
                    if any(z%3 == 2 for z in c))
    assert len(prices) == len(set(prices)) == 31
    for outside7 in (False, True):
        prefix = (31,61,7) if outside7 else (31,61)
        v = 10 if outside7 else 7
        w = 7 if outside7 else 31
        blocked = deficit = budget = 0
        for M in prices:
            m = M.bit_length()
            assert M < 2**m < 2*M
            k = m-v-8
            if k < 0:
                budget += 2
                continue
            base = Fraction(M*prod(p+1 for p in prefix), (1<<m)*prod(prefix))
            for h in (121,11**6):
                low = base if h > 121 else base*Fraction(122,121)
                top = base*Fraction(h+1,h)
                if low >= 1:
                    blocked += 1
                    continue
                gap = 1-top-Fraction(19,Q)
                assert gap > 0, (t,M,h,outside7,low,top)
                lower = max(w, -(-low//(1-low)))
                assert k < gap*(lower+1), (t,M,h,outside7,lower,gap,k)
                deficit += 1
        totals = [x+y for x,y in zip(totals, (budget,blocked,deficit))]
        print("Support",t,"outside 7",outside7,"budget exclusions",budget,
              "ratio exclusions",blocked,
              "minimum exclusions",deficit)
assert totals == [178, 8, 62]
print("Budget, ratio and minimum exclusions", totals)
for alpha in range(2,2049,4):
    assert pow(11, alpha, 61) == 60
    assert (11**alpha+1)%4 == 2
    assert 11**alpha == 121 or 11**alpha >= 11**6
print("Checked the shift of 11 for 512 exponents congruent to 2 modulo 4")
