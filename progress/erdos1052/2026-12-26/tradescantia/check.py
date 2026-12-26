"""Count feasible low residues independently, deriving the next Y bit by inversion."""
from math import gcd

if not __debug__:
    raise SystemExit("Run without -O")

DIGITS = {0, 1, 3, 7}
for p in (11, 13, 61):
    assert all(p % q for q in range(2, p))
    assert {pow(2, i, p) for i in range(p-1)} == set(range(1, p))
assert gcd(11, 13) == 1 and 11*13 == 143

def permitted(v, modulus, r):
    return (r-v) * pow(modulus, -1, 15) % 15 in DIGITS

alive = {0}
count = 1
for i in range(1, 118):
    m = 1 << i
    survivors = set()
    for old in alive:
        for a in (old, old + m//2):
            if a % min(m, 8) or not permitted(a, m, 0):
                continue
            y = (-pow(a+1, -1, m)) % m
            if permitted(y, m, 3):
                survivors.add(a)
    alive = survivors
    count += len(alive)
    if i in (21,117):
        z, expected, total = {21:(11,3,48),117:(59,15,972)}[i]
        assert len(alive) == expected and count == total
        assert all(a % (1 << z) == 0 for a in alive)
        print(i, "bits,", len(alive), "suffix pairs,", z, "forced zeros,", count, "total nodes")
print("Primitive root checks passed for 11, 13 and 61")
