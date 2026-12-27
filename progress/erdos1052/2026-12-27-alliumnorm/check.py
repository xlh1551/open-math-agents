"""Small independent checks of the equal-norm count and congruence argument."""
from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Assertions required")

for T in (12, 60, 120, 240, 480):
    groups = defaultdict(list)
    for u in range(1, T+1):
        for v in range(1, T+1):
            groups[u*u+u*v+v*v].append((u, v))
    moment = sum(len(ps)**2 for ps in groups.values())
    shells = defaultdict(set)
    for pairs in groups.values():
        for (a,b), (u,v) in combinations(pairs,2):
            assert u > a and v < b
            k = gcd(u-a, b-v)
            c, d = (u-a)//k, (b-v)//k
            X, Y = u+a, v+b
            ell = (2*X+Y)//d
            assert d*ell == 2*X+Y and c*ell == X+2*Y
            r = max(c,d)
            s = r.bit_length()-1
            R = 2**s
            assert R <= r < 2*R and 1 <= k <= T//R and 1 <= ell <= (6*T)//R
            code = (c,d,k,ell)
            assert code not in shells[s]
            shells[s].add(code)
    assert all(len(values) <= 24*T*T for values in shells.values())
    assert T*T+2*sum(map(len,shells.values())) == moment
    assert moment <= T*T*(1+48*T.bit_length())
    assert (T*T)**2 <= len(groups)*moment
    print("T, distinct values, ordered equal-norm pairs, shells", T,len(groups),moment,len(shells))

# This small grid tests the residue and spacing steps only. In particular
# it need not have the large side length of the asymptotic proof.
P = 2*3*5*7*11*13
M = 8*P
N, K, L = 16, 8, 8
A = 4
limit = isqrt(3*(M*A+1)**2)
sieve = bytearray([1])*(limit+1)
for p in range(2, isqrt(limit)+1):
    if sieve[p]:
        sieve[p*p::p] = bytes((limit-p*p)//p+1)
primes = [p for p in range(2,limit+1) if sieve[p]]


def divisors(n):
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
    if n > 1:
        yield n


values = set()
for i in range(1,A+1):
    for j in range(1,A+1):
        u, v = M*i, M*j+1
        if gcd(u,v) == 1:
            values.add(u*u+u*v+v*v)
ordered = sorted(values)
assert ordered and all(e+L<f for e,f in zip(ordered,ordered[1:]))
excluded = 0
for E in ordered:
    assert E % 16 == 1 and E % M == 1
    assert all(E % (4*p) == 1 for p in primes if p <= N)
    assert all(p > N and p % 6 == 1 for p in divisors(E))
    for e in range(E-L,E+1):
        for h in range((e-K)//4+1,(e+1)//4+1):
            if h % 4 == 1:
                w = E//4-h
                assert 1 < w <= N and h > N and gcd(h,w) > 1
                excluded += 1
assert excluded > 0
print("Fixed-period example, distinct endpoints and composite candidates",len(ordered),excluded)

cases = 0
for P in (1,2,105,30030,2**120):
    for j in (8*P,8*P+1,17*P,100*P):
        for H in ((32*P*j)**2,(32*P*(j+1))**2-1):
            assert j == isqrt(H)//(32*P)
            assert 3*(16*P*j)**2 <= H < (64*P*j)**2
            cases += 1
print("Cutoff and size checks",cases)
