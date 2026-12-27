"""Verify the Flax buckets by induction and by the uniform product sieve."""
from pathlib import Path
from ast import literal_eval
from math import prod, isqrt

if not __debug__:
    raise RuntimeError('Run with assertions enabled')
here = Path(__file__).resolve().parent
data = (here / 'FlaxData.lean').read_text()
rows = (here / 'FlaxRows.lean').read_text()
buckets = literal_eval(data.split('def flxData : List (List ℕ) := ')[1].split('def flxBucket')[0].strip())
divs = literal_eval(rows.split('def flxDivs : List ℕ := ')[1].split('def flxTest')[0].strip())
P = int(data.split('def flxP : ℕ :=')[1].split('def flxA')[0], 0)
keys = sum(buckets, [])
assert len(buckets) == 64 and len(keys) == 683 and sorted(set(keys)) == keys
assert all(q//2502 == i for i,b in enumerate(buckets) for q in b)
assert len(divs) == len(set(divs)) == 68 and P == prod(keys)
T = 160000
labels = (2,11,17,19,53,79)
B = P * prod(labels)**17
assert T < 2**18
assert (P.bit_length(),B.bit_length()) == (10199,10621)
print('product bits',P.bit_length(),'uniform multiple bits',B.bit_length())

# Directly build the eligible primes using only earlier ordinary children.
def prime(q):
    return q > 1 and all(q%d for d in range(2,isqrt(q)+1))
eligible = set()
dist = [0]*4
for q in range(7,T,6):
    if q in labels or q in (31,61) or not prime(q):
        continue
    y = q+1
    for p in labels:
        while y%p == 0:
            y //= p
    children = {p for p in eligible if y%p==0}
    if prod(children) == y:
        eligible.add(q)
        dist[len(children)] += 1
assert sorted(eligible) == keys
assert dist == [53,342,265,23]
print(len(keys),'vertices by ordinary child count',dist)

# Check exactly the interval partition used in flxRows.
hits = exceptions = excluded = valid = 0
used = set()
for i in range(8):
    for j in range(8):
        b = 8*i+j
        for k in range(417):
            q = 6*(417*b+k)+1
            if q >= T:
                continue
            assert (q//20016,q//2502%8,q//6%417) == (i,j,k)
            valid += 1
            if B%(q+1):
                continue
            if q in (1,31):
                exceptions += 1
            elif P%q == 0 and q in buckets[b]:
                hits += 1
            else:
                assert not prime(q)
                d = next(d for d in divs if 2<=d<q and q%d==0)
                used.add(d)
                excluded += 1
assert (valid,hits,exceptions,excluded) == (26667,683,2,1828)
print(valid,'positions,',hits,'listed,',exceptions,'exceptions,',excluded,
      'composites,',len(used),'distinct witnesses used')
