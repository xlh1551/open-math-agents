"""Exact arithmetic behind the cost-one contradiction."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod, isqrt


if not __debug__:
    raise SystemExit("Assertions required")


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def subsets(T):
    for k in range(len(T)+1):
        yield from combinations(sorted(T), k)


def shift(T):
    return prod(q+1 for q in T)


def heads(T):
    return {s for s in T if shift(T) % s}


def ratio(T):
    return Q(prod(T), shift(T))


assert all(prime((2**p+1)//3) for p in (13, 19))
roots = [r for r in range(4027) if r%8 == 3 and r%3 == 1 and (r+1)%53 == 0]
assert roots == [211, 1483, 2755]
assert all(not prime(r) or all((r-1)%p for p in range(31, r) if prime(p))
           for r in roots)
print("Small possible roots before order and primality checks", roots)

pool = {q for q in range(7, 512) if prime(q) and q%3 == 1}
sizes = [len(pool)]
for _ in range(3):
    pool = {q for q in pool if (512*prod(pool))%(q+1) == 0}
    sizes.append(len(pool))
assert pool == {7, 13, 31, 61, 103, 127, 181, 223, 433, 487}
print("Successive pool sizes", sizes)

H = 1+Q(1, 2**31)
passing = []
count = 0
for D in subsets(pool):
    if (2**90*prod(D))%shift(D):
        continue
    count += 1
    h = len(heads(D))
    tail = 1-2*(Q(h, 511)+Q(8, 21*512))
    for z in (11, 17, 41, 53):
        R = 4027 if z == 53 else 61
        lower = ratio(D)*Q(R, R+1)*tail
        for d in range(4, 9):
            x = Q(2**d, 3*z)
            if x < ratio(D) and lower <= H*x:
                passing.append((D, z, d))
assert count == 42 and passing == [((7, 13, 127), 53, 7)]
print("Admissible subsets and surviving triples", count, passing)

target = H*Q(128, 159)
for extra in (False, True):
    E = {7, 13, 127}
    if extra:
        E.add(1663)
    available = heads(E)
    assert available == ({1663, 127} if extra else {13, 127})
    # A crossing leaf has q+1 equal to a power of two times
    # a nonempty product of unused heads.
    for part in subsets(available):
        if not part:
            continue
        for a in range(1, 16, 2):
            q = 2**a*prod(part)-1
            if 512 <= q < 32768 and q != 1663 and prime(q):
                assert not extra and 13 in part and q >= 3301
    assert not prime(2047)
    loss = Q(8, 21*2048) + (Q(2, 32767) if extra else Q(1, 3300)+Q(1, 32767))
    lower = ratio(E)*Q(4027, 4028)*(1-2*loss)
    assert lower-target > Q(38, 10**6)
    print("Heads", sorted(available), "exact excess", lower-target)
