"""Independent checks of the second square inequalities and final residue obstruction."""
from math import isqrt

if not __debug__:
    raise SystemExit("Assertions required")

digits = {0, 1, 3, 7}
sums = {(x+y) % 15 for x in digits for y in digits}
assert sums.isdisjoint({11, 12, 13})
states = {(0, 0)}
total = terminal = 0
for i in range(1, 257):
    n = 1 << i
    states = {(c, s) for old_c, old_s in states
              for c in (2*old_c, 2*old_c+1)
              for s in (2*old_s, 2*old_s+1, 2*old_s+2)
              if c > 0 and c % 15 in digits and s % 15 in sums
              and (2*c + (c % 15 != 0))**2 < 4*n*(s+2)
              and n*s < (c+1)**2}
    total += len(states)
    for c, s in states:
        if s % 15 not in digits or n*(s+1) >= (c+1)**2:
            continue
        terminal += 1
        assert n*(s+2) == (c+1)**2 and s % 15 == 0
        if c == n-1:
            assert i % 4 == 1
        else:
            gap = n-1-c
            assert gap > 0 and gap.bit_count() == 1
            r = i - (gap.bit_length()-1)
            assert i % 4 == 3 and r >= 5 and r % 4 == 1 and 2*r+1 <= i
assert terminal > 0
print("Depths through 256, states and possible endpoints", total, terminal)

for z in (1, 8):
    for delta in (1, 2, 3):
        assert (z-delta-1) % 15 not in digits

count = 0
for a in (5, 8, 12, 25, 40, 63, 130):
    w = 1 << (a+2)
    for i in range(1, 96, 2):
        n = 1 << i
        m = 2*a+2+i
        for r in ([0] if i % 4 == 1 else range(5, (i-1)//2+1, 4)):
            b = n - ((1 << (i-r)) if r else 0)
            s = b*b//n - 2
            assert (s+2)*n == b*b and s % 15 == 0
            for shift in range(1, a+3):
                z = 1 << shift
                if (z*b-2) % 15 not in digits:
                    continue
                assert z % 15 in (1, 8) and z >= 4
                for y in (w//z, 2*w//z-1):
                    c = w*b-y-1
                    p = (1 << (m+1))-1-c
                    q = (1 << m)+s+1-c
                    u = 1 << (m+2)
                    assert p*p+y*(2*w*b-y) == u*q
                    assert (z*p+1)**2 < z*z*u*q < (z*p+4)**2
                    delta = isqrt(z*z*u*q)-z*p
                    assert (z-1-delta) % 15 not in digits
                    count += 1
assert count == 22680
print("Dyadic endpoint comparisons", count)
