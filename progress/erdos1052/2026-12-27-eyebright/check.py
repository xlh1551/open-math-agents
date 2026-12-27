"""Verify the Eyebright coefficients, pair bounds and smooth multipliers."""
from pathlib import Path
from ast import literal_eval
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
import re

if not __debug__:
    raise RuntimeError("Run without -O")
home = Path(__file__).resolve().parent
data = (home / 'EyebrightData.lean').read_text()
final = (home / 'EyebrightComplete.lean').read_text()
def table(source, prefix):
    return literal_eval(re.search(re.escape(prefix) + r'(\[[^\]]*\])', source).group(1))

def prime(x):
    return x > 1 and all(x % d for d in range(2, isqrt(x)+1))

S = {2,11,17,19,53,79}
ks = table(final, 'def eybKs : List ℕ := ')
sieve = table(final, 'def eybSieve : List ℕ := ')
assert len(sieve) == 123 and all(prime(p) and p not in S for p in sieve)
short = []
for k in range(2,2000,6):
    h = k
    for p in S:
        while h % p == 0:
            h //= p
    if h == 1:
        short.append(k)
    else:
        assert any(k % p == 0 for p in sieve)
assert len(ks) == 28 and ks == short
print(len(ks), "smooth multipliers and", len(sieve), "sieve primes verified")

B = 10**6
for mode, count in [('primary',163), ('secondary',163), ('tertiary',161)]:
    rows = table(data, '| '+mode+' => ')
    c = dict(rows)
    assert len(rows) == len(c) == count
    assert all(prime(q) and q % 6 == 1 and 1000 <= v <= B for q,v in rows)
    def retained(q):
        return 1-Q(c.get(q,B),q*B)
    def price(q):
        return (q-Q(c.get(q,B),B))/(q+1)
    for q in list(c) + [2, 3, 23, 29, 1000003]:
        boost = 1/retained(q)
        assert boost >= 1 and price(q)*boost == Q(q,q+1)
        assert retained(q) <= 1-Q(2,2000*q)
        if q not in c:
            assert retained(q) == 1-Q(2,2*q)
    pairs = 0
    small = 0
    exceptions = []
    for q,p in combinations(sorted(c),2):
        pairs += 1
        small += p < 1000
        b = retained(q)*retained(p)
        if b > 1-Q(1,q*p):
            exceptions.append((q,p))
            assert b <= 1-Q(1,2*q*p)
        for m in (2,4,6):
            assert b <= price(m*q*p-1)
    assert small == 231 and exceptions == [(43,73)]
    print(mode, count, "coefficients,", pairs, "pairs,", small, "small pairs, exception", exceptions)
