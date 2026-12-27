"""Test the support-41 binary prices using rational arithmetic."""
from pathlib import Path
from ast import literal_eval
from fractions import Fraction as Q
from itertools import combinations
from math import prod, isqrt
import re
if not __debug__:
    raise SystemExit("Enable assertions")
home = Path(__file__).resolve().parent
def text(module):
    return (home / ("Hellebore41"+module+".lean")).read_text()
def table(module, key):
    return literal_eval(re.search(r"def "+key+r" : List .*? := (\[[^]]*\])",text(module))[1])
def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def power(n,s):
    return 0 if n%s else 1+power(n//s,s)

B = 10**6
S = (11,17,19,41,79)
premiums = [(int(s),int(p)) for s,p in re.findall(r"if s = (\d+) then (\d+)",text("Rows"))]
assert premiums == list(zip(S,(28,25,25,3,3)))
rates = {s:Q(B+p,B) for s,p in premiums}
data = table("Data","hlbData")
c = dict(data)
ks = table("Smooth","hlbKs")
sieve = table("Smooth","hlbSieve")
divs = table("Rows","hlpDivs")
assert len(c) == len(data) == 165
assert all(1000<=v<=B and prime(q) and q%6==1 and q not in S for q,v in c.items())
assert len(divs) == len(set(divs)) == 61
assert all(prime(d) for d in divs+sieve)
assert all(d not in (2,*S) for d in sieve)
def smooth(k):
    for p in (2,*S):
        while not k%p:
            k //= p
    return k==1
candidates = range(2,2000,6)
assert ks == [k for k in candidates if smooth(k)] and len(ks)==28
assert all(k in ks or any(k%d == 0 for d in sieve) for k in candidates)
def y(q):
    return Q(q*B-c.get(q,B),(q+1)*B)
def ret(q):
    return 1-Q(c[q],B*q)
small = sorted(q for q in c if q<1000)
assert len(small)==24
pairs = 0
for q,p in combinations(small,2):
    limit = 1-Q(1,q*p)
    if (q,p) == (43,73):
        limit = min(y(6277),1-Q(1,2*q*p))
    assert ret(q)*ret(p) <= limit
    pairs += 1
print(len(c),"coefficients,",pairs,"small pairs,",len(ks),"smooth multipliers.")
weak = composite = exact = edges = 0
for k in ks:
    a = prod(rates[s] for s in S if k%s == 0)
    for q in c:
        r = q*k-1
        if ret(q) <= a*Q(r-1,r+1):
            weak += 1
        elif any(d<r and r%d==0 for d in divs):
            composite += 1
        else:
            assert ret(q)<=a*y(r)
            exact += 1
        if prime(r):
            assert ret(q) <= a*y(r) <= y(r)*prod(rates[s]**power(r+1,s) for s in S)
            edges += 1
assert weak+composite+exact == len(c)*len(ks) == 4620
print(weak,"default bounds,",composite,"proper factors,",exact,"table bounds.")
print(edges,"prime parent edges checked with both indicator and multiplicity prices.")
