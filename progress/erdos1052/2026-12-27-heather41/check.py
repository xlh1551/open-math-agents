"""Check the reserve arithmetic on sorted samples with exact fractions."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
assert "1 - (k:ℚ)/2^h" in (here / "Heather41Reserve.lean").read_text()
last = (here / "Heather41Complete.lean").read_text()
assert "l^15 * (hthTail 10 20 * (r*z))" in last
assert "(∑ q ∈ csmW n S false L, branchCost q) + 15 ≤ m" in last

def ratio(xs):
    return prod((Q(q, q+1) for q in xs), start=Q(1))

def charge(xs):
    return sum(((q+1) & -(q+1)).bit_length()-1 for q in xs)

def primes(h):
    q = 2**h + (1 - 2**h) % 6
    while True:
        if all(q % d for d in range(5, isqrt(q)+1, 2)):
            yield q
        q += 6

H = 2**20
assert 1 - Q(10, H) == Q(524283, 524288)
assert Q(H+1, H+2)**10 >= 1 - Q(10, H) > 0
small = [7, 13, 31, 37, 43, 61, 67, 73, 127, 157, 211, 313, 421, 823, 8191]
tests = 0
for h, k in ((2, 0), (8, 1), (12, 4), (20, 10)):
    pool = primes(h)
    large = [next(pool) for _ in range(k+3)]
    tail = 1 - Q(k, 2**h)
    for subset in combinations(large, k):
        for extra in ([], [large[-1]]):
            xs = sorted(set(small).union(subset, extra))
            cut = len(xs)-k
            w, removed = xs[:cut], xs[cut:]
            assert all(p > 2**h for p in removed)
            assert all((q+1) % p for q in w for p in removed)
            assert sum((Q(1, p-1) for p in removed), Q(0)) <= 1-tail
            assert ratio(removed) >= tail
            v, m = charge(w), 5 + charge(xs)
            assert v+5+k <= m
            if h == 20:
                assert 31 in w and 61 in w and v+15 <= m
            for l in (Q(1), Q(36001, 36000), Q(7, 6)):
                assert l**(v+5+k) * tail * ratio(w) <= l**m * ratio(xs)
            tests += 1
print("Support 41 reserve", 15, "retained fraction", 1-Q(10,H))
print(tests, "synthetic cuts checked at three rates each.")
