"""Signed exact orders, cancellation precision and compatible word endings."""
from itertools import product


def val(x):
    assert x
    return (x & -x).bit_length() - 1


def legal(n):
    return all(len(run) % 4 == 0 for run in bin(n)[2:].split("0"))


pairs = cuts = 0
for a, b in product(range(-191, 192), repeat=2):
    if not a or not b:
        continue
    i, j = val(a), val(b)
    assert val(-a) == i and a % (2 << i) == 1 << i
    assert val(a*b) == i+j
    if i != j:
        assert val(a+b) == val(a-b) == min(i, j)
    k = (a+b) % 13
    l = (a-b) % 11
    left = ((a << k) - (b << k)) % (1 << (k+l))
    assert (left == 0) == ((a-b) % (1 << l) == 0)
    pairs += 1

words = [n for n in range(1 << 16) if legal(n)]
for X, Y in product(words, repeat=2):
    assert val(X+1) % 4 == 0
    for p in range(18):
        y = Y >> p
        if y % 2:
            continue
        assert val(y+2) % 4 == 1
        t = val((X+1)-(y+2))
        assert t % 4 in (0, 1)
        f = (-y-1) % (1 << (t+1))
        assert val(X+f) == t
        cuts += 1
print(pairs, "signed pairs,", len(words), "words,", cuts, "cut comparisons")
