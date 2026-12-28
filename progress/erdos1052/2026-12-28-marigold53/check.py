"""Trace the three necessary bounds along every supplied selection."""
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
    paid = tables['lowkeys' if b else 'keys']
    free = {7,127,8191} if b else {7,31,127,8191}
    assert not free.intersection(paid) and len(set(paid)) == len(paid) == 36-7*b
    D = set(tables['discount']) - (set(tables['omit']) if b else set())
    cap = F(2,3)*delta*(1+F(1,11**(6-4*b)))*(1+F(1,17**8))**4
    constant = a**(16+6*b)*(1-F(11,2**23))*F(31*61,32*62)**b
    price = {q:y(q)*mu(debit(q)) for q in paid}
    floors = [(F(1),F(1))]
    for q in reversed(paid):
        assert 0 < w(q) <= 1 and price[q]>0
        x,z = floors[-1]
        floors.append((x*min(1,price[q]),z*min(1,price[q]/w(q))))
    visits = take = 0
    for h,G,E in rows:
        assert len(h)==5 and sum(h)==12 and set(G)<=free and set(E)<=set(paid)
        P = set(G+E)
        assert len(P)==len(G)+len(E)
        J,A = set(G),set(E)
        M = prod(p**e for p,e in zip(S,h,strict=True))
        m = M.bit_length()
        rho = F(2**(m+1),3*M)
        assert 0 < rho < 1
        u = constant*rho*prod(w(q) for q in D)/(a**m*cap*prod(w(q) for q in J))
        v = tail*prod(y(q) for q in J)/(mu(h)*rho*delta)
        for i,(f,g) in enumerate(reversed(floors)):
            visits += 1
            assert (J|A)==P and J.isdisjoint(A) and A<=set(paid[i:])
            charge = [sum(debit(q)[j] for q in A) for j in range(5)]
            assert all(c<=e for c,e in zip(charge,h,strict=True))
            assert not b or charge[0]==h[0]
            assert 0 < u <= u*prod(1/w(q) for q in A) <= 1
            assert 0 < v*f <= v*prod(price[q] for q in A) <= 1
            assert 0 < u*v*g <= u*v*prod(price[q]/w(q) for q in A) <= 1
            if i<len(paid) and (q:=paid[i]) in A:
                take += 1
                J.add(q)
                A.remove(q)
                h = [e-c for e,c in zip(h,debit(q),strict=True)]
                u /= w(q)
                v *= price[q]
        assert J==P and not A and u<=1 and v<=1 and (not b or h[0]==0)
    assert len(rows)==(165 if b else 144)
    print('low' if b else 'high',len(rows),'paths,',visits,'states,',take,'takes,',
          visits-len(rows)-take,'skips')
print('All supplied paths preserve inclusion, charges, prices and the three bounds')
