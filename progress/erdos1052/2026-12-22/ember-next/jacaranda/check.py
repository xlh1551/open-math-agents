"""Check distinct windows with positive rational residues."""
from math import gcd
if not __debug__:
    raise SystemExit("Run with assertions enabled")
def words(bits):
    if bits == 0:
        yield 0
        return
    for x in words(bits-1):
        yield 2*x
    if bits >= 4:
        for x in words(bits-4):
            yield 16*x+15
total = multi = shared = windows = 0
for w in range(4, 25):
    M = 1 << w
    for x in words(w-3):
        d = 1+8*x
        for Q in range(3,1200,2):
            A = Q*d%M
            if not 2*A<Q<=3*A:
                continue
            m = Q.bit_length()
            total += 1
            shared += gcd(Q,A)>1
            seen = set()
            for i in range(1, w-m+1):
                z, rem = divmod(Q*(d%(1 << i))-A,1 << i)
                y = ((d-1) >> i) % (1 << m)
                assert rem == 0 and 0<z<=Q and (Q*y+z)%(1 << m) == 0
                assert y not in seen
                seen.add(y)
                windows += 1
            multi += len(seen)>=2
print(total, "examples,", shared, "with shared factors,", windows, "windows,", multi, "multi-window examples")
assert (total,shared,windows,multi)==(1532,187,1665,395)
assert (2**24+16)**18 < 2**433
assert 40**18 <= 2**5*33**18
for m in range(1025):
    peak = 2*(m+(2**23*40**m)//33**m)
    assert 18*(peak.bit_length()-1)<=432+5*m
assert 2*7 < 17 <= 3*7 and 2**((7).bit_length()+1)<=17<2**((7).bit_length()+2)
print("Power bounds and 1025 extremal counts checked")
