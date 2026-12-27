"""Small independent checks of the counting, covering, and interval steps.

The CRT examples use reduced cutoffs. The general parameter choice, not
numerically feasible for these examples, is proved in AgeratumGrowth.
"""
from math import factorial, gcd, isqrt, prod

if not __debug__:
    raise SystemExit("Enable assertions.")

def primes(limit):
    mask = bytearray([1]) * (limit+1)
    mask[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if mask[p]:
            mask[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p in range(2, limit+1) if mask[p]]

def check_totient():
    for k in range(1, 10):
        D = 2**k
        Q = factorial(D)
        phi = Q
        for p in primes(D):
            phi = phi//p*(p-1)
        assert k*phi <= 2*Q
    print("Dyadic totient inequality checked for k = 1 through 9")

def cover(C, D, x):
    assert 1 <= C <= D <= x
    M, Q = factorial(C), factorial(D)
    V = Q//M
    ps = primes(x*x)
    small = [p for p in ps if p <= x]
    large = [p for p in ps if x < p <= C*x]
    phi = sum(gcd(a, Q)==1 for a in range(Q))
    counts = [0]*V
    for n in large:
        js = [j for j in range(V) if gcd(n+M*j, Q)==1]
        assert len(js) <= phi and len({(n+M*j)%Q for j in js}) == len(js)
        for j in js:
            counts[j] += 1
    j = min(range(V), key=counts.__getitem__)
    z = M*j
    assert V*counts[j] <= len(large)*phi
    residues = {p: (z if p <= D else 0) for p in small}
    smooth, spare = [], []
    for n in range(1, C*x+1):
        if any((n+r)%p==0 for p,r in residues.items()):
            continue
        if all(n%p for p in ps if D < p <= n):
            smooth.append(n)
        else:
            assert n in large and gcd(n+z, Q)==1
            spare.append(n)
    assert len(spare)==counts[j]
    extras = smooth+spare
    fresh = [p for p in ps if p>x]
    assert len(extras) <= len(fresh)
    for p,n in zip(fresh, extras):
        residues[p] = (-n)%p
    # Incrementally solve the simultaneous congruences in (x², x²+period].
    a, period = 0, 1
    for p,r in residues.items():
        a += period*((r-a)*pow(period,-1,p)%p)
        period *= p
    A = x*x+1+(a-x*x-1)%period
    assert x*x<A<=x*x+period and period<=prod(small)*(x*x)**len(extras)
    assert all((A-r)%p==0 for p,r in residues.items())
    for n in range(1, C*x+1):
        assert any(1<p<A+n and (A+n)%p==0 for p in residues)
    print("C, D, x =", C, D, x, "offsets", C*x, "fresh assignments", len(extras))

def check_gap():
    ps = primes(100000)
    p,q = max(zip(ps,ps[1:]), key=lambda pair:pair[1]-pair[0])
    assert q-p > 4*(p.bit_length()-1)+1
    # Fern gives 4h <= e+1 with h prime. Check the height reduction using
    # the largest such h over a concrete block just before the next prime.
    lo, hi = 4*(q-1)-32, 4*(q-1)
    for e in range(lo, hi+1):
        h = max(r for r in ps if 4*r<=e+1)
        assert h==p and 4*h+4*(e.bit_length()-1) <= e
    print("Consecutive primes", p, q, "height test across", hi-lo+1, "exponents")

check_totient()
for args in [(2,5,32), (3,6,64), (4,7,128), (5,8,256)]:
    cover(*args)
check_gap()
