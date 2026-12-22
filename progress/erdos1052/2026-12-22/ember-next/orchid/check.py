"""Independent finite checks of Orchid's prefix and rounding identities."""
from collections import defaultdict
from fractions import Fraction

pairs = set()
cases = 0
for k in range(10):
    m = k + 2
    Y = 2**m
    by_prefix = defaultdict(set)
    for extra in range(6):
        a = m + extra
        X = 2**a
        j = a + 4
        for D in range(X,2*X):
            d = 2**j - D
            w = D >> extra
            z = ((d-1) >> extra) % 2**(m+3)
            assert z % Y + w + 1 == 2*Y
            value, rem = divmod((2**k)*D*D,X*X)
            if rem == 0 or value%2:
                continue
            q = value+1
            assert w*w < 4*Y*q < w*w + 8*Y
            by_prefix[z % Y].add(q)
            pairs.add((k,z%Y))
            cases += 1
    assert all(len(qs) == 1 for qs in by_prefix.values())

assert Fraction(117,89)**38 <= 2**15
assert (2*13*60)**38 <= 2**418
assert 418+608+(12+2)*15 == 1236
for t in range(10000):
    assert (2*t+5)**76 <= 2**(608+t)
print(f"Checked {cases} odd rounding cases across {len(pairs)} (K, prefix) pairs")
