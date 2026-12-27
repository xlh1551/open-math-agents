"""Independent single-edge and debit checks for the three binary tables."""
from ast import literal_eval
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt, prod
from random import Random
import re

if not __debug__:
    raise RuntimeError("Run without -O")
home = Path(__file__).resolve().parent
data = (home / '../2026-12-27-eyebright/EyebrightData.lean').read_text()
smooth = (home / '../2026-12-27-eyebright/EyebrightComplete.lean').read_text()
src = (home / 'FeverfewRows.lean').read_text()
def table(src, prefix):
    return literal_eval(re.search(re.escape(prefix) + r'(\[[^\]]*\])', src).group(1))

def prime(p):
    return p > 1 and all(p % j for j in range(2,isqrt(p)+1))

def val(n,p):
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

B = 10**6
S = [11,17,19,53,79]
ks = table(smooth,'def eybKs : List ℕ := ')
divs = table(src,'def ffwDivs : List ℕ := ')
assert len(ks) == 28 and len(divs) == len(set(divs)) == 64
assert all(prime(d) for d in divs)
rng = Random(53)
for name,expected in [('primary',(28,25,25,3,3)), ('secondary',(12,12,9,3,4)),
                      ('tertiary',(10000,15,4,2,10))]:
    c = dict(table(data,'| '+name+' => '))
    premiums = literal_eval(src.split('| '+name+' => ')[1].splitlines()[0])
    assert premiums == expected
    rates = {s:Q(B+x,B) for s,x in zip(S,premiums)}
    def debit(q):
        return prod(rates[s]**val(q+1,s) for s in S)
    def y(q):
        return Q(q*B-c.get(q,B),(q+1)*B)
    def charge(W,s):
        return sum(val(q+1,s) for q in W)
    worst = excluded = exact = edges = 0
    valid = []
    for q,v in c.items():
        for k in ks:
            r = q*k-1
            a = prod(rates[s] for s in S if k%s==0)
            left = Q(q*B-v,q*B)
            if left <= a*Q(r-1,r+1):
                worst += 1
            elif any(1<d<r and r%d==0 for d in divs):
                excluded += 1
            else:
                assert left <= a*y(r)
                exact += 1
            if prime(r):
                assert left <= a*y(r) <= debit(r)*y(r)
                valid.append((q,r))
                edges += 1
    assert worst + excluded + exact == len(c)*len(ks)
    print(name, "default parent", worst, "proper divisor", excluded,
          "exact parent", exact, "prime edges", edges)
    # Sample forests of disjoint edges and compare actual charged prices
    # after a random partition of the leaves.
    for _ in range(50):
        W, L = set(), set()
        for q,r in rng.sample(valid,25):
            if q not in W and r not in W:
                W.update([q,r])
                L.add(q)
        T = W | {3,31,61}
        E = {q for q in L if rng.randrange(2)}
        price = prod(y(q) for q in E) * prod(y(q)*debit(q) for q in L-E)
        rhs = prod(rates[s]**(charge(T,s)-charge(E,s)) for s in S)
        assert rhs == prod(debit(q) for q in T-E)
        assert price <= rhs*prod(Q(q,q+1) for q in W)
print("150 synthetic forests checked with exact rational arithmetic")
