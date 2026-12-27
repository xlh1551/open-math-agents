"""Independent finite checks of the residue argument and examples."""
from math import isqrt

if not __debug__:
    raise SystemExit("Enable assertions.")

def prime(x):
    return x > 1 and all(x % a for a in range(2, isqrt(x)+1))

def admissible(x):
    return all(d % 6 == 1 for d in range(2, x+1) if x % d == 0 and prime(d))

numbers = [x for x in range(1, 1001) if admissible(x)]
assert 1 in numbers and 7*13 in numbers and 5*5 not in numbers
for e in numbers:
    assert e % 6 == 1
    for p in range(1, e+1):
        if e % p:
            continue
        r = e//p
        assert p % 6 == r % 6 == 1
        assert r+4 != 3*p and r+2 != 5*p

# Exhaust every residue class of m, b and t for p=r=1 mod 6.
# Equality modulo six suffices for the two necessary conditions.
cases = 0
for m in range(6):
    for b in range(6):
        for t in range(6):
            p, r = 7, 13
            if (b*r-m*(p-1)-t) % 6 == 0:
                assert t == b
            if (b*r+t-m*(p-1)) % 6 == 0:
                assert (t+b) % 6 == 0
                if b == 1:
                    assert t == 5
            cases += 1

print(len(numbers), "exponents up to 1000 with all prime factors 1 mod 6")
print(cases, "residue triples checked for both signs")
for m, c, residue in [(3,2,1), (5,2,3), (3,4,5), (3,8,1), (41,4,1)]:
    assert all((m*p-c) % 6 == residue for p in range(7, 1000, 6))
    print(f"{m}p-{c} has residue {residue} mod 6")
