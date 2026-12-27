"""Exact arithmetic checks for the paid leaf factors and their overlap."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def prime(q):
    return q > 1 and all(q % p for p in range(2, isqrt(q)+1))


def Y(q):
    if q in (13, 43, 61, 67, 73, 127, 313):
        return F(4*q-1, 4*(q+1))
    if q in (7, 31, 37, 157):
        return F(8*q-5, 8*(q+1))
    return F(q-1, q+1)


table = {11: (F(171, 176), F(174, 176)),
         17: (F(267, 272), F(270, 272)),
         19: (F(291, 304), F(150, 152)),
         41: (F(162, 164), F(162, 164)),
         53: (F(210, 212), F(210, 212)),
         79: (F(1251, 1264), F(630, 632))}


def L(s, h):
    a, b = table[s]
    return a * b**(h-1) if h else F(1)


def valuation(y, s):
    h = 0
    while y % s == 0:
        h += 1
        y //= s
    return h


# The congruences restrict k=(q+1)/s. Enumerate one full period.
for s, (a, b) in table.items():
    ks = [k for k in range(1, 31) if (k*s-1) % 6 == 1 and k % 5]
    head, second = ks[:2]
    assert (head, second) == ((4, 16) if s % 3 == 2 else (2, 8))
    assert prime(head*s-1) and Y(head*s-1) == a
    assert 0 < a <= b <= 1-F(2, second*s)
    assert all(L(s, h+1) <= L(s, h) for h in range(32))
    print("s", s, "first q", head*s-1, "next lower limit", second*s-1)

# These are test sets subject only to local necessary conditions.
# They need not come from an integer satisfying FiveNoFive.Data.
pool = [q for q in range(7, 100001, 6) if (q+1) % 5 and prime(q)]
for t in (41, 53):
    S = (11, 17, 19, t, 79)
    labels = {q: [s for s in S if (q+1) % s == 0]
              for q in pool if q not in S}
    V = set()
    for s in S:
        hits = [q for q, indices in labels.items() if s in indices]
        assert Y(hits[0]) == table[s][0]
        assert all(Y(q) >= table[s][1] for q in hits[1:])
        V.update(hits[:2])
    V.add(next(q for q, indices in labels.items() if len(indices) > 1))
    V.add(next(q for q, indices in labels.items()
               if any(valuation(q+1, s) > 1 for s in indices)))
    assert len(V) <= 12
    count = overlap = excess = 0
    for size in range(len(V)+1):
        for W in combinations(sorted(V), size):
            shifts = prod(q+1 for q in W)
            charges = {s: valuation(shifts, s) for s in S}
            visits = Counter(s for q in W for s in labels[q])
            assert all(visits[s] <= charges[s] for s in S)
            bound = prod(L(s, charges[s]) for s in S)
            grouped = prod(Y(q)**len(labels[q]) for q in W)
            assert bound <= grouped <= prod(Y(q) for q in W)
            count += 1
            overlap += sum(visits.values()) > size
            excess += sum(charges.values()) > sum(visits.values())
    assert overlap and excess
    print("Support", t, "sets", count, "with overlap", overlap, "with excess", excess)

    # Grouping repeated labels agrees with a product in list order.
    tests = 0
    for row in combinations_with_replacement(S, 4):
        lhs = prod(L(s, row.count(s)) for s in S)
        rhs = prod(table[s][int(s in row[:i])] for i, s in enumerate(row))
        assert lhs == rhs
        tests += 1
    assert tests == 70
    print("Support", t, "quadruples", tests)


def free_factor(bits):
    a = 1 if bits & 1 else F(51, 64)
    b = 1 if bits & 2 else F(243, 256)
    return a*b*F(507, 512)*F(3071, 3072)


cases = 0
for actual in range(4):
    for known in range(4):
        if known & actual == known:
            assert 0 < free_factor(known) <= free_factor(actual)
            cases += 1
assert cases == 9
print("Verified all", cases, "permitted pairs of known and actual omissions")
