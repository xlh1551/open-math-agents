"""Independent checks of the finite parts of the two endpoint bounds."""
from itertools import product

if not __debug__:
    raise SystemExit("Assertions required")
digits = {0, 1, 3, 7}
phases = [l for l in range(1, 60, 4)
          if all((2**(l+k)-2**(k+1)+1) % prime
                 for k in (3, 4, 11, 12) for prime in (7, 11, 13, 31, 41))]
assert phases == [1]

# With c_0 = 0 track 12 further bits. A positive even c is forbidden.
S = {0}
for step in range(1, 13):
    S = {2*p+b for p in S for b in (0, 1)
         if (2*p+b) % 15 in digits and (2*p+b+1) % 7 and (2*p+b+1) % 31}
    assert S and all(c == 0 or c % 2 for c in S)

# At t-1 enumerate the two carries, two next bits and both digit residues.
# The endpoint is even at t=m. Otherwise also enforce the next child relation.
live = set()
for r, w, c, y, carry, i, b in product(range(4), (1, 3), digits, digits, range(2), range(2), range(2)):
    if (c+y-3*2**((r-1) % 4)+2**w+2-carry) % 15:
        continue
    C, Y = (2*c+i) % 15, (2*y+b) % 15
    if C not in digits or Y not in digits:
        continue
    next_carry = 2*carry+i+b-1
    if next_carry not in (0, 1):
        continue
    assert next_carry == 1
    if b == 1 and ((2*C) % 15 not in digits or (2*Y) % 15 not in digits):
        continue
    assert C == Y == 0
    assert (w+6-2*r) % 4 == 1
    live.add((r, w))
assert live == {(0, 3), (1, 1)}
print('Height phases', phases, 'remaining (t, e) mod 4', sorted(live))
print('12-step values', sorted(S))
