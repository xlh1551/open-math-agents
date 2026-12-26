"""Independent checks for the (2,3) exclusion, using signed integers."""
from itertools import product
from collections import Counter

if not __debug__:
    raise SystemExit("Run without -O")

R = {0,1,3,7}
SQUARE = (7,11,13,31,41)
HIGH = SQUARE + (61,151)
LOW = (11,13)
for z in HIGH + (15,):
    assert pow(2,60,z) == 1
SQ = {z: {x*x % z for x in range(z)} for z in SQUARE}
counts = Counter()

def periodic(t0, h, e, extra):
    # Use t0 itself in this calculation, including t0 > 60.
    low = LOW + ((61,) if extra else ())
    queue = [1]
    depth = 51 if extra else min(t0-4,51)
    for i in range(depth+1):
        nxt = []
        for r in queue:
            counts['extended' if extra else 'basic'] += 1
            top = 2**(t0-1+i) + r
            c = 2**(t0+i) - 1 - top
            y = 2**(t0-2+i) + r + 2**(i+1)*(2**(t0-2+2*h) - 2**e - 1)
            if c % 15 not in R or y % 15 not in R:
                continue
            if any((2**(h+t0-1+i) - top) % z == 0 for z in HIGH):
                continue
            if any((y+1) % z == 0 for z in low):
                continue
            nxt.extend((2*r,2*r+1))
        queue = nxt
        if not queue:
            return False
    return True

def endpoint(t, h, k, n):
    if k < 2*t-4 or k+t-1 < 27 or (k+t-1)%4 != 3:
        return False
    if n%2 or (k >= t+2 and n%8):
        return False
    d = (n+1)**2 + 2**(k+2*h)*(n+1) - 2**(k+3-t)
    return all(d%z in SQ[z] for z in SQUARE)

def ordinary(t,h,e):
    queue = [(2**(t-1)+1,2**(t-3))]
    for i in range(125):
        k = t-1+i
        nxt = []
        for p,n in queue:
            counts['ordinary'] += 1
            if not (p*p < 2**(k+2)*(n+1) and 2**(k+2)*n < (p+1)**2):
                continue
            if (2**(k+1)-p-1)%15 not in R or (n+2**i*(2**t-9))%15 not in R:
                continue
            if any((2**(h+k)-p)%z == 0 for z in HIGH):
                continue
            y = n + 2**i*(2**(t-2+2*h)-2**e-1)
            if any((y+1)%z == 0 for z in LOW):
                continue
            assert not endpoint(t,h,k,n), (t,h,e,k,p,n)
            nxt.extend((2*p+b,2*n+c) for b,c in product((0,1),repeat=2))
        if not nxt:
            return i
        queue = nxt
    raise AssertionError((t,h,e,"surviving pair"))

rows = list(product(range(26,86,4), range(1,60,4), range(7,60,12)))
assert len(rows)==1125
special = [row for row in rows if periodic(*row,False)]
assert special == [(46,17,19), (58,17,19), (58,53,7)]
assert all(not periodic(*row,True) for row in special)
ends = {(t+b,h,e):ordinary(t+b,h,e) for t,h,e in special for b in (0,60)}
assert max(ends.values())==124
print("Periodic triples",len(rows),"requiring extra checks",special)
print("Ordinary triples and final rejection depths",ends)
print("Node visits",dict(counts))
for t in range(26,4097,4):
    t0 = 26+(t-26)%60
    assert t0 <= t and t0%4 == 2 and (t0-2)%60 == (t-2)%60
    assert t >= 120 or t in (t0,t0+60)
    assert 4*((t-3)//4)+1 == t-5
print("Exponent and representative checks passed through t=4096")

# Test the short congruence argument using the common period of Z.
possible = [r for r in range(2,115) if any(
    (z+2-r)%16 == 0 and (z-r-6)%15 == 0 and (z//16)%15 in R
    for z in range(240))]
assert possible == [114]
for t in range(26,4097,4):
    assert 4*((t-7)//4)+1 == t-9
print("The two congruences and fourth prefix digit exclude r=2 through 113")
