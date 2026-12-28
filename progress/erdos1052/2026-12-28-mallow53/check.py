"""Compare normalized and original price tests on the archived numerical records."""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from math import prod
from pathlib import Path
import gzip
import json

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
folder = here.parent / '2026-12-28-cost12'
if not folder.exists() and (here.parent / 'eyr').is_dir():
    folder = here.parent / 'eyr'
def read(name, digest):
    raw = (folder/name).read_bytes()
    assert sha256(raw).hexdigest() == digest
    return json.loads(gzip.decompress(raw) if name.endswith('.gz') else raw)

tables = read('cost12-tables.json','c308318af9334642610d408b51adad477d0e5c6cb32a8d39134a03fcefc7fc1e')
records = read('cost12-primary14.json.gz','7dc6442bda21bf06bb7fe62b4d1b314955c686a5ec2f6264bc5c57c3d2f93c30')
assert len(records)==2
S = (11,17,19,53,79)
unit = 10**6
a = F(14001,14000)
delta = 1+F(1,2**30)
coef = dict(tables['coefficients'])
rates = tuple(F(unit+t,unit) for t in tables['primary'])
W = {p:F(n,10**9) for p,_,_,n in tables['outside']}
def w(q):
    return W.get(q,F(1))
def y(q):
    return F(q*unit-coef.get(q,unit),(q+1)*unit)
def mu(v):
    return prod(t**e for t,e in zip(rates,v,strict=True))
def debit(q):
    x = q+1
    v = []
    for s in S:
        k = 0
        while x%s==0:
            x //= s
            k += 1
        v.append(k)
    return tuple(v)
tail = y(131071)*y(524287)*(1-F(1,805306368))
for b,rows in zip((1,0),records,strict=True):
    available = set(tables['lowkeys' if b else 'keys'])
    free = {7,127,8191} if b else {7,31,127,8191}
    D = set(tables['discount']) - (set(tables['omit']) if b else set())
    assert D <= available|free and not available & free
    assert all(w(p)==1 for p in (available|free)-D)
    assert all(not any(debit(q)) for q in free)
    cap = F(2,3)*delta*(1+F(1,11**(6-4*b)))*(1+F(1,17**8))**4
    constant = a**(16+6*b) * (1-F(11,2**23)) * F(31*61,32*62)**b
    groups = defaultdict(set)
    for v,G,E in rows:
        assert len(v)==5 and min(v)>=0 and sum(v)==12
        assert set(G)<=free and set(E)<=available
        X = frozenset(G+E)
        assert len(X)==len(G)+len(E)
        M = prod(p**e for p,e in zip(S,v,strict=True))
        m = M.bit_length()
        rho = F(2**(m+1),3*M)
        assert 0 < rho < 1
        residual = [e-sum(debit(q)[i] for q in E) for i,e in enumerate(v)]
        assert min(residual)>=0 and (not b or residual[0]==0)
        first = constant*rho*prod(w(q) for q in D)/(a**m*cap*prod(w(q) for q in G))
        second = tail*prod(y(q) for q in G)/(mu(v)*rho*delta)
        out = first*prod(1/w(q) for q in E)
        binary = second*prod(y(q)*mu(debit(q)) for q in E)
        assert 0 < out <= 1 and 0 < binary <= 1
        assert out == constant*rho*prod(w(q) for q in D-X)/(a**m*cap)
        assert binary == tail*prod(y(q) for q in X)/(mu(residual)*rho*delta)
        groups[tuple(v)].add(X)
    count = 0
    for pool in groups.values():
        minimal = [X for X in pool if not any(Y<X for Y in pool)]
        assert all(any(Y<=X for Y in minimal) for X in pool)
        count += len(minimal)
    assert (len(rows),len(groups),count) == ((165,11,66) if b else (144,11,56))
    print("low" if b else "high",len(rows),"records,",len(groups),"vectors,",count,"minimal sets")
print("Both rational identities agree on every supplied record")
