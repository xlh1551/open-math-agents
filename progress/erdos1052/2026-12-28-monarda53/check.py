"""Match the proof intervals and independently recompute all paid searches."""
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
ranges = {0:[],1:[]}
for letter in 'ABCDEFGHIJK':
    text = (here/('Monarda53'+letter+'.lean')).read_text()
    for n,branch,lo,hi in re.findall(r'^theorem mnx_(\d+) : mmxBatch (true|false) (\d+) (\d+) = true := by decide \+kernel$',text,re.M):
        assert int(n)==sum(map(len,ranges.values()))
        ranges[int(branch=='true')].append((int(lo),int(hi)))
assembly = (here/'Monarda53Complete.lean').read_text()
for b,name in ((1,'Low'),(0,'High')):
    blocks = ranges[b]
    assert len(blocks)==(16 if b else 69)
    src = assembly.split('def mnx'+name+' :')[1].split('theorem')[0]
    assert [(int(a),int(c)) for a,c in re.findall(r'\((\d+),(\d+)\)',src)]==blocks
    assert [j for lo,hi in blocks for j in range(lo,hi+1)]==list(range(2029))
    assert all(lo<=hi for lo,hi in blocks)
def vectors(k,d):
    if d==1:
        yield (k,)
        return
    for x in range(k+1):
        for v in vectors(k-x,d-1):
            yield (x,)+v

def free_sets(keys):
    out = [frozenset()]
    for p in keys:
        out += [X|{p} for X in out]
    return out

for b,rows in zip((1,0),records,strict=True):
    paid = tables['lowkeys' if b else 'keys']
    free = [7,127,8191] if b else [7,31,127,8191]
    assert not set(free).intersection(paid) and len(set(paid))==len(paid)==36-7*b
    D = set(tables['discount']) - (set(tables['omit']) if b else set())
    cap = F(2,3)*delta*(1+F(1,11**(6-4*b)))*(1+F(1,17**8))**4
    constant = a**(16+6*b)*(1-F(11,2**23))*F(31*61,32*62)**b
    base = constant*prod(w(q) for q in D)/cap
    subsets = [(G,base/prod(w(q) for q in G),tail*prod(y(q) for q in G)/delta)
               for G in free_sets(free)]
    expected = {(tuple(h),frozenset(G),frozenset(E)) for h,G,E in rows}
    assert len(expected)==len(rows)
    masks = defaultdict(set)
    for h,G,E in expected:
        masks[h].add(G|E)
    for h,X in masks.items():
        masks[h] = {A for A in X if not any(B<A for B in X)}
    actual = set()
    essential = set()
    steps = []
    f = g = F(1)
    for q in reversed(paid):
        c = y(q)*mu(debit(q))
        f *= min(1,c)
        g *= min(1,c/w(q))
        steps.append((q,debit(q),w(q).denominator,w(q).numerator,
                      c.numerator,c.denominator,f.numerator,f.denominator,g.numerator,g.denominator))
    steps.reverse()
    stats = [0]*9

    def walk(i,A,r,u,d,v,e):
        if i==len(steps):
            if u>d or v>e:
                stats[6] += 1
                return
            if b and r[0]:
                stats[7] += 1
                return
            assert (h,G,A) not in actual
            actual.add((h,G,A))
            matches = [X for X in masks.get(h,()) if X<=G|A]
            assert matches
            if len(matches)==1:
                essential.add((h,matches[0]))
            stats[8] += 1
            return
        q,c,j,k,x,z,fn,fd,gn,gd = steps[i]
        if u>d:
            stats[0] += 1
        elif v*fn>e*fd:
            stats[1] += 1
        elif u*v*gn>d*e*gd:
            stats[2] += 1
        else:
            stats[3] += 1
            walk(i+1,A,r,u,d,v,e)
            t = tuple(l-m for l,m in zip(r,c,strict=True))
            if min(t)>=0:
                stats[4] += 1
                walk(i+1,A|{q},t,u*j,d*k,v*x,e*z)
            else:
                stats[5] += 1

    count = accepted = 0
    work = [0]*len(ranges[b])
    for h in vectors(12,5):
        p,q,r,s,t = h
        code = 169*p+13*q+r
        (block,) = (i for i,(lo,hi) in enumerate(ranges[b]) if lo<=code<=hi)
        assert (code//169,code//13%13,code%13,s,12-p-q-r-s)==h
        before = stats[3]
        count += 1
        M = prod(p**i for p,i in zip(S,h,strict=True))
        m = M.bit_length()
        rho = F(2**(m+1),3*M)
        if rho>=1:
            continue
        accepted += 1
        X,Y = rho/a**m,1/(rho*mu(h))
        for G,U,V in subsets:
            u,v = U*X,V*Y
            walk(0,frozenset(),h,u.numerator,u.denominator,v.numerator,v.denominator)
        work[block] += stats[3]-before
    assert sum(work)==stats[3]==(142272 if b else 615522)
    print(len(work),"intervals, largest interval",max(work),"splits")
    assert actual==expected
    assert (count,accepted,len(masks))==(1820,1065,11)
    assert essential=={(h,A) for h,sets in masks.items() for A in sets}
    assert (len(essential),stats[7],stats[8])==((66,17,165) if b else (56,0,144))
    assert stats[3]==stats[4]+stats[5]
    assert sum(stats[:3]+stats[6:])==accepted*len(subsets)+stats[4]
    print("low" if b else "high",count,"vectors,",accepted,"admissible,",len(subsets),"free sets each")
    print("  outside, binary and joint cuts",*stats[:3])
    print("  splits, takes, unaffordable",*stats[3:6])
    print("  leaves failing price tests, failing exact payment, covered",*stats[6:])
    print("  groups",len(masks),"indispensable masks",len(essential))
print("All surviving assignments agree exactly with both archived lists")
