"""Independent finite checks for the two harmonic estimates and forced vertices."""
from fractions import Fraction as F
from math import ceil, isqrt, lcm, prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q) + 1))


def shifts(support):
    # Enumerate by prime powers instead of checking each even integer.
    found = {2}
    for p in (2,) + support:
        fresh = set()
        for y in found:
            while y <= 2**18:
                fresh.add(y)
                y *= p
        found = fresh
    return sorted(found)


# Reconstruct Chrysanthemum's column for rate one from the keys alone.
keys = [7, 13, 31, 37, 43, 61, 67, 73, 103, 127, 
        151, 157, 163, 211, 241, 271, 313, 373, 421, 487, 
        541, 577, 607, 631, 823, 967, 1087, 1153, 1213, 1291, 
        1303, 1801, 1933, 2143, 2311, 2503, 2887, 3001, 3343, 3361, 
        3391, 3607, 4027, 4327, 4597, 4621, 4663, 4831, 5167, 5323, 
        6781, 7207, 7213, 8053, 8191, 9241, 9661, 10333, 14407, 15583, 
        16381, 18481, 20023, 24007, 28813]
C = {}
for q in reversed(keys):
    assert q not in C and prime(q) and q % 6 == 1
    requirements = [F(2, 38)]
    for k in range(2, 38, 6):
        if k % 5 == 0 or any(k % p == 0 and p < q for p in (7, 13)):
            continue
        r = k*q - 1
        if prime(r):
            requirements.append((1 + C.get(r, F(1))) / k)
    C[q] = F(ceil(10**6 * max(requirements)), 10**6)
    assert 0 <= C[q] <= 1


def Y(q):
    return (q - C.get(q, F(1))) / (q + 1)


floor = F(6619, 10000)
common = None
for t, suffix, count, small, p0, r0 in [(41, "FortyOne", 327, 28, 66474, 147),
                                         (53, "FiftyThree", 317, 31, 66379, 142)]:
    S = (11, 17, 19, t, 79)
    seq = shifts(S)
    E = [y for y in seq if y <= 8192 or y % 6 != 2 or not prime(y - 1)]
    Z = {y - 1 for y in seq if y <= 8192 and y % 6 == 2 and prime(y - 1)}
    assert len(E) == count and len(Z) == small
    source = Path(__file__).with_name("Clover" + suffix + ".lean").read_text()
    body = source.split("def clvRows", 1)[1].split("theorem clv_support", 1)[0]
    rows = [(int(y), int(d)) for y,d in re.findall(r"\((\d+), (\d+)\)", body)]
    assert [y for y, _ in rows] == E
    for y,d in rows:
        if y > 8192 and y % 6 == 2:
            assert 1 < d < y-1 and (y-1) % d == 0
    B = lcm(*E)
    M = sum(B//y for y in E)
    assert str(B) in source and str(M) in source and F(M, B) == sum(F(1,y) for y in E)
    R = prod(F(s,s-1) for s in S) - F(M,B)
    P = prod(Y(q) for q in Z)
    assert 0 < R <= F(r0,100000) and P >= F(p0,100000)
    rounded = F(p0,100000)*(1 - 2*F(r0,100000))
    assert P*(1-2*R) >= rounded > floor
    print("support", t, "rows", count, "proper divisors", sum(d > 0 for _,d in rows),
          "terminals", len(Z), "rounded lower bound", rounded)
    common = Z if common is None else Z & common

cap = {a: F(2,3)*(1+F(1,2**17))*(1+F(1,11**a))*(1+F(1,17**4))**4 for a in (2,4)}
assert cap[4] < cap[2]
for q in (7,31,37,43,67):
    assert q in common and floor > Y(q)*cap[2]
print("First five forced terminals checked for both supports")

assert {31,241,967} <= common
assert 44 % 11 == 0 and 242 % 121 == 968 % 121 == 0
assert 11**2+1 == 2*61 and 61+1 == 2*31
pair = F(31*61,32*62)
adjusted = {2: floor*pair / prod(Y(q) for q in (31,241,967)), 4: floor}
for a in (2,4):
    for q in (127,157):
        assert q in common and adjusted[a] > Y(q)*cap[a]
    print("exponent", a, "terminal gaps for 127 and 157 positive")

parents = [(7,8,13), (31,8,61), (37,32,73), (13,44,103)]
gaps = {}
for q,K,r in parents:
    eligible = set()
    for k in range(2,K,6):
        if k % 5 == 0 or any(k % p == 0 and p < q for p in (7,13)):
            continue
        if (k*q) % (q*q) == 0:
            continue
        if prime(q*k-1):
            eligible.add(q*k-1)
    assert eligible == {r}
    assert F(2,K) < C[q]
    gain = (q-F(2,K))/(q-C[q])
    for a in (2,4):
        gaps[(a,r)] = adjusted[a]*gain-cap[a]
assert min(gaps, key=gaps.get) == (2,103)
assert min(gaps.values()) > F(48,10**6)
print("Parent tests",len(gaps),"minimum gap in millionths, rounded down",int(min(gaps.values())*10**6))

forced = [7,13,31,37,43,61,67,73,103,127,157]
assert set(forced) == {7,31,37,43,67,127,157} | {r for _,_,r in parents}
assert all(prime(q) and q % 6 == 1 for q in forced)
assert all((pow(17,a,p)+1) % p == 0 for a,p in [
    (8,18913), (16,257), (32,1409), (64,769), (128,3329)])
print("Forced primes", *forced)
print("Five lifting factors for 17 checked")
