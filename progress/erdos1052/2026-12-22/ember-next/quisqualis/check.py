"""Independent finite arithmetic for the Quisqualis bounds."""
from math import gcd
if not __debug__:
    raise SystemExit("Assertions required")

# The powers used by the low and high prefix tests cover all nonzero residues.
for p in (11, 13, 19, 29):
    powers = {pow(2, i, p) for i in range(p-1)}
    assert powers == set(range(1, p))
    assert all(any((y+b) % p == 0 for b in powers) for y in powers)
    assert all(any((y*b+1) % p == 0 for b in powers) for y in powers)
assert pow(2, 60, 143) == 1 and gcd(143, 2) == 1
assert 15*143 == 2145 and 2145*19 == 40755 and 40755*29 == 1181895

def endpoints(modulus, bits, primes, prune):
    states = {0}
    for i in range(1, bits+1):
        width = 1 << (bits-i)
        children = (2*x+b for x in states for b in (0, 1))
        states = {y for y in children if y % 15 in (0, 1, 3, 7)
                  and all((y+1) % p for p in primes)
                  and (not prune or (-width*y) % modulus < width)}
    return {y for y in states if y and y % modulus == 0}

# Cross-check Lean's interval guard by also enumerating every unpruned path.
for modulus, length, primes, first in [
    (2145, 25, (7, 31), 67093455),
    (40755, 48, (7, 11, 13, 19, 31), 562820827549695),
    (1181895, 53, (7, 11, 13, 19, 31), 18010130383568895),
]:
    for bits in (length, length+1):
        raw = endpoints(modulus, bits, primes, False)
        assert raw == endpoints(modulus, bits, primes, True)
        if bits == length:
            assert not raw
        else:
            assert min(raw) == first
    print("Modulus", modulus, "clear through", length, "first hit at next depth", first)

def depth(t):
    return min(t-11, max(t-25, (t+10)//2), max(t-48, (t+16)//2),
               max(t-53, (t+26)//2))

for t in range(25, 10001):
    a = depth(t)
    assert (a < t-11) == (t >= 33)
    assert (a == t-53) == (t >= 131)
    assert a == t-11 or any(t+length <= 2*a+2 and t-a <= width
                            for length, width in [(11,25),(17,48),(27,53)])
print("Checked depth transitions for 25 through 10000")
