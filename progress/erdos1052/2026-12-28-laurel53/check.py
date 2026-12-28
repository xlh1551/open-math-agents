"""Rebuild the allowed primes and rational weights of Laurel53."""
from ast import literal_eval
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path
from random import Random

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
here = Path(__file__).resolve().parent
def extract(src, key, end):
    return literal_eval(src.split("def "+key+" :")[1].split(":=")[1].split("def "+end)[0].strip())

data, rows, weights = [(here / ("Laurel53"+n+".lean")).read_text()
                       for n in ("Data", "Rows", "Weights")]
buckets = extract(data, "lrsData", "lrsBucket")
divs = extract(rows, "lrsDivs", "lrsTest")
prices = extract(weights, "lrwData", "lrwDiscount")
discount = extract(weights, "lrwDiscount", "lrwD")
keys = sum(buckets, [])
assert len(buckets) == len(prices) == 64
assert len(keys) == 183 and keys == sorted(set(keys))
assert all(q//222 == i for i, b in enumerate(buckets) for q in b)
assert [[q for q, _, _, _ in bucket] for bucket in prices] == buckets
table = {q:(c,e,p) for bucket in prices for q,c,e,p in bucket}
P = int(data.split("def lrsP : ℕ :=")[1].split("def lrsA")[0], 0)
assert P == prod(keys) and P.bit_length() == 2094
labels = (2,11,17,19,53,79)
B = P * prod(labels)**13
T = 14000

def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))

# Independent construction by stripping labels and earlier children.
cs = {}
for q in range(7,T,6):
    if q in labels or not prime(q):
        continue
    y = q+1
    for p in labels:
        while y % p == 0:
            y //= p
    children = [p for p in cs if y%p == 0]
    if prod(children) == y:
        cs[q] = children
assert list(cs) == keys
assert 31 in keys
assert len(set(divs)) == len(divs) == 23 and all(prime(d) for d in divs)
hits = invalid = one = 0
for i in range(64):
    for j in range(37):
        q = 6*(37*i+j)+1
        if q >= T or B % (q+1):
            continue
        if q == 1:
            one += 1
        elif q in buckets[i]:
            assert P%q == 0
            hits += 1
        else:
            assert any(d<q and q%d == 0 for d in divs)
            invalid += 1
assert (hits, invalid, one) == (183,342,1)
print(hits, "eligible primes,", invalid, "composites and the value one.")
print("Ordinary child counts", sorted(Counter(map(len,cs.values())).items()))

rate = Q(T+1,T)
scale = 10**9
def val(q):
    return ((q+1)&-(q+1)).bit_length()-1
def factor(q):
    return rate**val(q) * Q(q,q+1)
parents = defaultdict(list)
for r, children in cs.items():
    if children:
        parents[children[0]].append(r)
w, boost = {}, {}
for q in reversed(keys):
    offers = [w[r]*prod(boost[t] for t in cs[r][1:]) for r in parents[q]]
    best = min(1, factor(q)*min([Q(1)]+offers))
    w[q] = Q((scale*best)//1,scale)
    assert w[q] == Q(table[q][0],scale) and 0 < w[q] <= 1
    boost[q] = factor(q)/w[q]
    assert boost[q] >= 1
assert discount == [q for q in keys if not cs[q] and w[q]<1]
assert len(discount) == 27
counts = Counter()
for q, (c,e,p) in table.items():
    assert val(q) == e
    if c == scale:
        assert p == 0
        counts["unit"] += 1
    elif q in discount:
        assert p == 0
        counts["discount"] += 1
    elif q == 6277:
        assert p == 0 and cs[q] == [43,73]
        assert all(w[q]*boost[r] < 1 for r in cs[q])
        counts["pair"] += 1
    else:
        assert p == cs[q][0] and p <= 6967 and prime(p)
        assert w[q]*boost[p] >= 1
        counts["single"] += 1
    assert (w[q] if q in discount else 1) <= w[q]*prod(boost[t] for t in cs[q])
print("Price checks", sorted(counts.items()))
removed = {31,61,241,967,3343,4597,4663,5323,13903}
low = [q for q in discount if q not in removed]
assert len(low) == 20
assert all((q+1)%11 or q in (43,373) for q in low)
print("Discount counts",len(low),"low,",len(discount),"high")
rng = Random(T)
trees = {}
for q in keys:
    trees[q] = {q}.union(*(trees[p] for p in cs[q]))
for _ in range(100):
    W = set()
    for q in rng.sample(keys, 24):
        new = trees[q]
        children = [p for r in new for p in cs[r]]
        if W.isdisjoint(new) and len(children) == len(set(children)):
            W.update(new)
    removed = {q for q in discount if q not in W and rng.randrange(2)}
    assert prod(w[q] for q in discount if q not in removed) <= prod(factor(q) for q in W)
print("100 closed forest products with disjoint deletions checked.")
