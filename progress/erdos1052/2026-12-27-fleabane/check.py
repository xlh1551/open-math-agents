"""Recompute the outside prices, then verify all local and product comparisons."""
from pathlib import Path
from ast import literal_eval
from fractions import Fraction as Q
from math import prod, isqrt
from collections import Counter
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")
home = Path(__file__).resolve().parent
src = (home / 'FleabaneData.lean').read_text()
flax = (home / '../2026-12-27-flax/FlaxData.lean').read_text()
def block(text, first, last):
    return literal_eval(text.split(first)[1].split(':=')[1].split(last)[0].strip())
data = block(src,'def flbData :','def flbDiscount')
discount = block(src,'def flbDiscount :','def flbD :')
keys = block(flax,'def flxData :','def flxBucket')
assert len(data) == len(keys) == 64
assert [[q for q,_,_,_ in b] for b in data] == keys
V = {q:(v,e,p) for b in data for q,v,e,p in b}
assert len(V) == 683 and len(discount) == len(set(discount)) == 44

B = 10**9
rate = Q(160001,160000)
def val(q):
    return ((q+1)&-(q+1)).bit_length()-1
def F(q):
    return rate**val(q)*Q(q,q+1)
def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))

# Dependency order for the prices is the reverse of the child order.
cs = {q:sorted(p for p in V if (q+1)%p==0) for q in V}
parents = {q:[] for q in V}
for r,C in cs.items():
    if C:
        parents[C[0]].append(r)
w = {}
def boost(p):
    return F(p)/w[p]
for q in sorted(V,reverse=True):
    bids = [w[r]*prod(boost(t) for t in cs[r][1:]) for r in parents[q]]
    best = min(Q(1), F(q)*min([Q(1)]+bids))
    w[q] = Q((best*B).__floor__(),B)
    assert w[q] == Q(V[q][0],B)
assert discount == sorted(q for q in V if not cs[q] and w[q]<1)
assert sum(not C for C in cs.values()) == 53
print(len(w),"prices rebuilt,",len(discount),"discounted keys")

counts = Counter()
used = set()
for q,(v,e,p) in V.items():
    assert 0 < v <= B and e == val(q) and boost(q)>=1
    if v==B:
        counts['unit'] += 1
    elif q in discount:
        assert not p
        counts['discount'] += 1
    elif q==6277:
        assert cs[q] == [43,73]
        assert w[q]*boost(43)*boost(73) >= 1
        assert all(w[q]*boost(t)<1 for t in cs[q])
        used.update(cs[q])
        counts['pair'] += 1
    else:
        assert p in cs[q] and boost(p) == max(map(boost,cs[q]))
        assert w[q]*boost(cs[q][0])>=1
        assert (q+1)%p==0 and 2<=p<=78121 and prime(p)
        assert all(p%s for s in (2,11,17,19,53,79))
        assert all(p%d for d in range(7,min(281,p),6))
        assert w[q]*boost(p)>=1
        used.add(p)
        counts['single'] += 1
    assert (w[q] if q in discount else 1) <= w[q]*prod(boost(t) for t in cs[q])
assert counts == dict(unit=161,discount=44,single=477,pair=1)
assert len(used) == 142
print(dict(counts),len(used),"distinct child witnesses")

# Sample disjoint closed forests. For each, vary the set deleted from
# the discounted product and compare against all weighted factors.
rng = Random(160001)
def descendants(q):
    return {q}.union(*(descendants(p) for p in cs[q]))
for i in range(100):
    W = set()
    occupied = set()
    for q in rng.sample(list(V),30):
        new = descendants(q)
        children = [p for r in new for p in cs[r]]
        if new.isdisjoint(W) and len(children)==len(set(children)):
            W.update(new)
            occupied.update(children)
    assert occupied<=W
    E = {q for q in discount if q not in W and rng.randrange(2)}
    left = prod(w[q] for q in discount if q not in E)
    actual = prod(w[q] for q in discount if q in W)
    assert left <= actual <= prod(F(q) for q in W)
print("100 forest products and disjoint deletions checked")
