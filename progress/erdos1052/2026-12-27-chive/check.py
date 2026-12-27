"""Enumerate cost-four states independently using exact rational ratios."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

C = 2**50
Q = C+1
FACTORS = {11: (F(171,176), F(174,176)), 17: (F(267,272), F(270,272)),
           19: (F(291,304), F(150,152)), 41: (F(162,164), F(162,164)),
           53: (F(210,212), F(210,212)), 79: (F(1251,1264), F(630,632))}


def v2(x):
    assert x > 0
    return (x & -x).bit_length()-1


def prices(support, seven, exceptional11):
    free = F(507,512)*F(3071,3072)
    if not seven:
        free *= F(51,64)
    if not exceptional11:
        free *= F(243,256)
    for row in combinations_with_replacement(support,4):
        M = prod(row)
        m = M.bit_length()
        W = free*prod(FACTORS[q][int(q in row[:j])] for j,q in enumerate(row))
        if 1 < F(3*M,2*2**m) <= (1+F(1,2**17))/W:
            assert m <= 25
            yield M,m


def options(support, indices, slots, cap):
    # Take each selected index zero or one time. Preserve duplicates.
    odd = [1]
    for p in indices:
        odd += [z*p for z in odd if 2*z*p <= cap]
    for p in support:
        basis = odd[:]
        power = p
        while 2*power <= cap:
            odd.extend(z*power for z in basis if 2*z*power <= cap)
            power *= p
    for z in odd:
        for i in range(1,slots+1):
            y = z << i
            if y > cap:
                break
            yield y


def check(t):
    support = (11,17,19,t,79)
    counts = Counter()

    def visit(prefix):
        counts['prefixes'] += 1
        counts['depth'] = max(counts['depth'],len(prefix)+1)
        assert len(prefix) < 12
        xs = tuple(powers.values()) + prefix
        R = F(M,2**m)*prod(F(x+1,x) for x in xs)
        slots = m-sum(v2(x+1) for x in xs)-reserve
        if R >= 1 or slots < 0:
            return
        gap = 1-R-F(26,Q)
        if gap <= 0:
            counts['unresolved'] += 1
            return
        last = prefix[-1] if prefix else minimum
        lower = max(last+1, -(-R//(1-R)))
        cap = min(C,slots//gap)
        if cap <= lower:
            return
        for y in options(support,tuple(powers)+prefix,slots,cap):
            counts['shifts'] += 1
            q = y-1
            if q < lower or q % 6 != 1 or q in support:
                continue
            if any(q > p and q % p == 0 for p in range(5,114,2)):
                continue
            assert R*y <= q and q > last and y*gap <= slots
            visit(prefix+(q,))

    for seven,a,b in product((False,True),repeat=3):
        if b and not seven:
            continue
        reserve = 10-2*(a+b)
        minimum = 7 if seven and not b else 30
        for M,m in prices(support,seven,a):
            for i,j in product([0,2,6,10,14] if a else [0], [0,4,12] if b else [0]):
                powers = {}
                if seven:
                    powers[7] = 7
                if a:
                    powers.update({31:31,61:61})
                if b:
                    powers.update({157:157,41761:41761})
                if i:
                    powers[11] = 11**i
                if j:
                    powers[17] = 17**j
                assert all(0 < x < C for x in powers.values())
                if sum(v2(x+1) for x in powers.values()) + reserve > m:
                    counts['overbudget'] += 1
                    continue
                counts['starts'] += 1
                visit(())
    keys = ('overbudget','starts','prefixes','shifts','depth','unresolved')
    print('Support', t, ', '.join(f'{k} {counts[k]}' for k in keys))
    return tuple(counts[k] for k in keys)


assert check(41) == (68,298,1360,22544,8,0)
assert check(53) == (58,341,1325,10321,9,0)
