"""Reconstruct the paid rows from prime valuations and direct suffix products."""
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
from re import findall
src = (here/'Meadowsweet53Data.lean').read_text()
blocks = findall(r'def msw(?:Low|High) : List MttRow := \[(.*?)\]',src,flags=16)
for b,block in zip((1,0),blocks,strict=True):
    raw = findall(r'⟨([^⟩]*)⟩',block)
    paid = tables['lowkeys' if b else 'keys']
    assert len(paid)==len(set(paid))==len(raw)==36-7*b
    credit = {k:y(k)*mu(debit(k)) for k in paid}
    for i,row in enumerate(raw):
        numbers = [int(n.strip(),0) for n in row.split(',')]
        q,x,d,p,r,s,t,z,n,a,l,ld,u,ud = numbers
        assert q==paid[i] and debit(q)==(p,r,s,t,z)
        suffix = paid[i:]
        f = prod(min(F(1),credit[k]) for k in suffix)
        g = prod(min(F(1),credit[k]/w(k)) for k in suffix)
        expected = [v for factor in (w(q),credit[q],f,g)
                    for v in (factor.numerator,factor.denominator)]
        assert [x,d,n,a,l,ld,u,ud]==expected
    print('low' if b else 'high',len(raw),'rows,',5*len(raw),'valuations,',
          4*len(raw),'reduced fractions')
print("Every key, charge, factor and inclusive suffix product agrees")
