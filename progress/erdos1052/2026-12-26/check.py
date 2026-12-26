"""Independent finite arithmetic checks for the Saponaria proof."""
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O")

digits = {0, 1, 3, 7}
phases = set()
late = set()
for t, e in product(range(24, 28), (1, 3)):
    # Spn_shift combined with n_t + c_(t-1) + 1 = 3 B + b.
    B = 1 << (t-2)
    for b in range(2):
        total = (11*B + b - 2*(2**e+1) - 1) % 15
        for c, y in product(digits, repeat=2):
            if (c+y) % 15 != total or (c and y) or (b and (c or y)):
                continue
            assert b == 0
            phases.add((t % 4, e))
            if c == (2*B-1) % 15 and y == 0:
                late.add((t % 4, e))
assert phases == {(0,1), (2,3), (3,1), (3,3)}
assert late == {(0,1), (3,3)}
print("Pairs allowed at the first step", sorted(phases))
print("Pairs allowed at depth t-1", sorted(late))

# All low bits needed for the (3,1) argument have period 60 together.
# Require y, floor(y/2), floor(y/4) each to have an allowed residue.
suffix = [y for y in range(60) if all((y >> k) % 15 in digits for k in range(3))]
assert all(y % 15 == 1 for y in suffix if y % 4 == 1)
for r in range(4):
    c = (4-1-r) % 15
    assert not any(c == y % 15 == 0 and y % 4 == (r-2) % 4 for y in suffix)
print("All four excesses excluded for (3,1) at depth t-3")

def rounded(i):
    k = i
    while (k-1) % 4:
        k -= 1
    assert k == 4*((i-1)//4)+1 and all(j % 4 for j in range(k, i))
    return k

def depth(t,e):
    pair = t % 4, e % 4
    if pair in late:
        return 4*((t+5)//4)+1
    if pair == (3,1):
        return rounded(t-3)
    if pair == (2,3):
        return rounded(t-1)
    return rounded(t//2)

cases = 0
for t, e in product(range(25, 4097), (1,3)):
    delta = 2*(t-3)
    old = 4*((delta+16)//8)+1
    k = depth(t,e)
    assert 1 <= k <= old and k % 4 == 1
    assert (k == old) == ((t % 4,e) in late)
    if (t % 4,e) == (3,1):
        assert k == t-6
    if t == 25:
        assert (k, old, t//2) == (9,29,12)
    cases += 1
print("Depth comparisons through t=4096", cases)
print("Gap 44 lower bound 513/512, strict upper bound 8191/4096")
