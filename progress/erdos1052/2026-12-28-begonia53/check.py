"""Check the multiplicity and divisor-count estimates in Begonia53.

The optional argument is the common parent of the published siblings.
This check is self-contained.
"""
from collections import Counter
from itertools import combinations_with_replacement
from math import prod
import sys

if not __debug__ or len(sys.argv) > 2:
    raise SystemExit("Usage: python3 -B check.py [ember-next] (assertions enabled)")

# A single multiplicity of five or more consumes all five tested powers.
assert all(min(e, 5) == 5 for e in range(5, 19))
assert all(e+1 <= 2**e for e in range(5))
rows = [a for r in range(5) for a in combinations_with_replacement(range(1,5),r)
        if sum(a) <= 4]
stats = Counter()
boundary = []
maxima = dict.fromkeys(range(5), 0)
for profile in combinations_with_replacement(rows, 5):
    m = sum(map(sum, profile))
    if m > 4:
        continue
    stats[m] += 1
    b = sum(prod(e+1 for e in row) for row in profile)
    assert b <= sum(2**sum(row) for row in profile) <= 4 + 2**m
    maxima[m] = max(maxima[m], b)
    # The additional count includes all m prime powers, and may
    # also include non-prime-power indices. Require m <= E <= 16-b.
    for e in range(m, min(b-5,16-b)+1):
        assert b <= 12
        if b == 12:
            boundary.append((profile,e))
assert maxima == {0: 5, 1: 6, 2: 8, 3: 12, 4: 20}
assert len(boundary) == 3
print("Prime multiplicity profiles by total multiplicity", dict(sorted(stats.items())))
print("Maximum divisor sums before the union constraint", maxima)
print("Boundary profiles and allowable extra counts", boundary)
print("All compatible divisor sums are at most 12")
