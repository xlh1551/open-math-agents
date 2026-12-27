"""Independent exact checks of the weights and sample forests."""
from fractions import Fraction as F
from itertools import combinations
from math import prod, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def prime(q):
    return q >= 2 and all(q % j for j in range(2, isqrt(q)+1))


low = {13, 43, 61, 67, 73, 127, 313}
mid = {7, 31, 37, 157}


def c(q):
    return F(1, 4) if q in low else F(5, 8) if q in mid else F(1)


def weight(q):
    return (q-c(q))/(q+1)


for q in sorted(low | mid):
    assert prime(q) and q % 6 == 1
    r = 2*q-1
    if q in low:
        assert not prime(r)
    else:
        assert prime(r) and r in low
        assert weight(r) * q/(q-c(q)) == 1
print("Multiplier two:", len(low), "composite parents,", len(mid), "equalities")

# Check every allowed edge with parent at most 100,000, including
# those with both endpoints outside the two exceptional sets.
edges = equal = 0
for r in range(7, 100001, 6):
    if not prime(r):
        continue
    for d in range(1, isqrt(r+1)+1):
        if (r+1) % d:
            continue
        for q in {d, (r+1)//d}:
            if q % 6 != 1 or not prime(q):
                continue
            assert ((r+1)//q) % 6 == 2
            factor = weight(r) * q/(q-c(q))
            assert factor >= 1
            edges += 1
            equal += factor == 1
print("Parent up to 100000:", edges, "edges,", equal, "equalities")

# A finite test of the pairing argument alone. Require each child
# to have at most one parent. Allow vertices with several children.
pool = [q for q in range(7, 158, 6) if prime(q) and q not in (19, 79)]
assert len(pool) == 15
children = {r: {q for q in pool if (r+1) % q == 0} for r in pool}
Y = {q: weight(q) for q in pool}
R = {q: F(q, q+1) for q in pool}
old = {q: F(q-1, q+1) for q in pool}
tested = improved = 0
for size in range(len(pool)+1):
    for W in combinations(pool, size):
        used, leaves = set(), set()
        for r in W:
            kids = children[r].intersection(W)
            if used & kids:
                break
            used.update(kids)
            if not kids:
                leaves.add(r)
        else:
            lower = prod(Y[q] for q in leaves)
            assert lower <= prod(R[q] for q in W)
            tested += 1
            previous = prod(old[q] for q in leaves)
            assert previous <= lower
            improved += previous < lower
print("On", 2**len(pool), "subsets:", tested, "separated,", improved, "strict improvements")

# Among exponents through 11, retain just those producing primes.
small = [2**v-1 for v in range(1, 12, 2) if prime(2**v-1)]
assert small == [7, 31, 127]
assert list(map(weight, small)) == [F(51, 64), F(243, 256), F(507, 512)]
# For each odd exponent v >= 13 allow the full loss 2/2^v, even
# when the value is composite. This is a geometric progression.
tail = 1 - F(2, 2**13)/(1-F(1, 4))
assert tail == F(3071, 3072)
for omit in ((), (7,), (31,), (7, 31)):
    active = [q for q in small if q not in omit]
    floor = tail * prod(weight(q) for q in active)
    for size in range(len(active)+1):
        for sub in combinations(active, size):
            assert floor <= tail * prod(weight(q) for q in sub)
    print("Omitted", omit, "free product lower bound", floor)
