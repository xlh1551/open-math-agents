"""Check the cofactor condition when the initial period has excess valuation."""
from math import gcd
if not __debug__:
    raise SystemExit("Run with assertions enabled")


def primes(q):
    r = 3
    while r*r <= q:
        if q%r == 0:
            yield r
            while q%r == 0:
                q //= r
        r += 2
    if q > 1:
        yield q


def valuation(q,p):
    assert q > 0
    v = 0
    while q%p == 0:
        v += 1
        q //= p
    return v


pairs = excess = checked = 0
for Q in [*range(3, 512, 2), 1093, 3511]:
    L = sum(gcd(i,Q)==1 for i in range(1,Q))
    diff = (1<<L)-1
    assert diff%Q == 0
    for p in primes(Q):
        pairs += 1
        z = valuation(diff,p)
        excess += z > valuation(Q,p)
        if Q in (1093, 3511):
            assert z >= 2
        for n in [z,z+1,z+2,z+9,z+50]:
            R = Q**n
            T, rem = divmod(R,p**z)
            assert T > 0 and rem == 0
            j = L*T
            residue = pow(2,j,p*R)
            assert residue%R == 1 and residue != 1
            checked += 1
print(pairs, "prime choices,", excess, "with excess valuation,", checked, "periods")
