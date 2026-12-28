"""Check free factors, mask groups and the base-13 indexing independently."""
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
import re
from ast import literal_eval
from itertools import product

src = (here/'Mimosa53Data.lean').read_text()
for b,name,rows in zip((1,0),('Low','High'),records,strict=True):
    flagtext = src.split('def mmx'+name+'Flags :')[1].split('\ndef ')[0]
    flags = re.findall(r'⟨([^⟩]+)⟩',flagtext)
    free = [7,127,8191] if b else [7,31,127,8191]
    D = set(tables['discount']) - (set(tables['omit']) if b else set())
    cap = F(2,3)*delta*(1+F(1,11**(6-4*b)))*(1+F(1,17**8))**4
    constant = a**(16+6*b)*(1-F(11,2**23))*F(31*61,32*62)**b
    outer = constant*prod(w(q) for q in D)/cap
    seen = set()
    for row in flags:
        J,o,d,c,e = literal_eval('('+row+')')
        G = frozenset(J)
        assert len(G)==len(J) and G not in seen and G<=set(free)
        assert (o,d)==(outer/prod(w(k) for k in G)).as_integer_ratio()
        assert (c,e)==(tail*prod(y(k) for k in G)/delta).as_integer_ratio()
        seen.add(G)
    assert len(seen)==2**len(free)
    groups = literal_eval(src.split('def mmx'+name+'Groups :')[1].split(':=')[1].split('\ndef ')[0].strip())
    want = defaultdict(set)
    for v,G,E in sorted(rows,key=lambda row:len(row[1])+len(row[2])):
        X = frozenset(G+E)
        if not any(Y<=X for Y in want[tuple(v)]):
            want[tuple(v)].add(X)
    assert len(groups)==len(want)==11 and len(dict(groups))==11
    total = 0
    for v,masks in groups:
        assert all(M==sorted(set(M)) for M in masks)
        assert len(masks)==len(want[v]) and set(map(frozenset,masks))==want[v]
        total += len(masks)
    assert total==56+10*b
    print(name,len(flags),'free selections,',len(groups),'vectors,',total,'minimal exclusions')

decoded = set()
for i in range(13**3):
    p,q,r = i//169,(i//13)%13,i%13
    assert i==169*p+13*q+r
    for s in range(13-p-q-r):
        h = (p,q,r,s,12-p-q-r-s)
        assert h not in decoded
        decoded.add(h)
assert len(decoded)==1820 and decoded=={h for h in product(range(13),repeat=5) if sum(h)==12}
print("Every cost-12 vector occurs exactly once in the full index interval")
