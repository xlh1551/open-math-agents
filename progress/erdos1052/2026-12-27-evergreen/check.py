"""Synthetic checks of all-child price cancellation and the smooth multiplier split."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod, isqrt
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q)+1))

def smooth(x):
    for p in (2,11,17,19,53,79):
        while x % p == 0:
            x //= p
    return x == 1

# Exhaustively build examples of the one- and two-child conditions.
Qset = [q for q in range(7, 251, 6) if prime(q) and q not in {11,17,19,31,53,61,79}]
mult = [k for k in range(2, 2000, 6) if smooth(k)]
assert len(mult) == 28
single = pair = 0
for q in Qset:
    for k in mult:
        r = q*k-1
        if not prime(r):
            continue
        assert r % 6 == 1 and (r+1) % (q*q) and smooth((r+1)//q)
        single += 1
for q, p in combinations(Qset, 2):
    for k in mult:
        r = q*p*k-1
        if not prime(r):
            continue
        assert (r+1) % (q*q) and (r+1) % (p*p) and r % 6 == 1
        assert r+1 == 2*q*p or r+1 >= 4*q*p
        pair += 1

# Build forests in topological order, with at most one parent per vertex.
rng = Random(358)
tests = count = 0
for size in range(1, 70):
    V = list(range(1,size+1))
    for _ in range(20):
        children = {i: [] for i in V}
        for i in V[:-1]:
            if rng.randrange(4):
                children[rng.randrange(i+1,size+1)].append(i)
        T = [i for i in V if not children[i]]
        U = [i for i in V if children[i]]
        a = {i: Q(rng.randrange(100,130),100) for i in V}
        b = {i: Q(rng.randrange(100,160),100) for i in V}
        w = {i: (Q(1,2) if i in T else Q(1)/(a[i]*prod(b[q] for q in children[i]))) for i in V}
        assert all(w[i]*a[i]*prod(b[q] for q in children[i]) >= 1 for i in U)
        assert prod(w[i] for i in T) <= prod(a[i] for i in U)*prod(w[i]*b[i] for i in V)
        count += sum(len(children[i]) > 1 for i in U)
        tests += 1
print("smooth multipliers", len(mult), "single", single, "pair", pair,
      "synthetic forests", tests, "branching vertices", count)
