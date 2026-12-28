"""Check both prefix exclusions and compare two numerical continuation rules."""
from ast import literal_eval
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd, prod
from collections import Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent

def source(name, digest):
    package = name.lower()+'53'
    parent = here.parent/('2026-12-28-'+package)
    if not parent.is_dir():
        parent = here.parent/package
    raw = (parent/(name+'53Data.lean')).read_bytes()
    assert sha256(raw).hexdigest()==digest
    return raw.decode()

def field(text,name):
    return literal_eval(text.split('def '+name+' :')[1].split(':=')[1].split('\ndef ')[0].strip())

groups = source('Mimosa','f98d3b4bbcf54ea2793d985c82cf3531d365e568703edce4a8c4b2782e85c041')
catalogue = source('Myrtle','5669fe204d9608cb9eb3481480d229ab77baedf4323fdbafd88fd3a7961c2abf')
rows = field(catalogue,'myxUniverse')
assert len(rows)==153
cases = [(b,h,sets) for b,name in [(1,'Low'),(0,'High')]
         for h,sets in field(groups,'mmx'+name+'Groups')]
assert len(cases)==22 and sum(len(sets) for b,h,sets in cases)==122
S = (11,17,19,53,79)
L = 22000
R = 2**28
assert 66+28*(66-5-10)==1494<=1523

base = here.parent / '2026-12-28-narcissus53'
if not base.exists():
    base = here.parent / 'narcissus53'
raw = (base/'trial.log').read_bytes()
assert sha256(raw).hexdigest()=='d149255fe323c5fb0d37ce9abf66c808d701f3ba5dafd1f2d22968cec82ff493'
trial = [list(map(int,line.split())) for line in raw.splitlines()]
assert len(trial)==22 and all(len(line)==11 and line[-2:]==[0,0] for line in trial)

delta = 2**500


def stop(u,v,j,p0):
    assert u>v>0
    a,d = u*delta, v*(delta+1)
    if p0>j and a*(p0-j)>d*p0:
        return 'coarse'
    m = (u-1).bit_length()
    for k in range(15,7,-1):
        H = (((1564160*16)>>k)-70)//16
        if m>H:
            continue
        if k>=j:
            assert u<=2**H
            return 'den'
        t = min(120,(H-m)//(j-k))
        r = 1<<t
        if r<p0:
            continue
        assert 0<r and u*r**(j-k)<=2**H
        c = j-k-1
        if p0+1>c and a*(p0+1-c)*(r-k-1)>d*(p0+1)*r:
            assert k+1<=r and 0<=c<=p0+1
            assert Q(p0+1-c,p0+1)*Q(r-k-1,r)>Q(v,u)*Q(delta+1,delta)
            return 'two'
        if a*(r-j)<=d*r:
            continue
        if not c:
            return 'zero'
        lo = max(p0,v//(u-v)+1)
        z = a*(r-k-1)
        hi = min(r-1,c*z//(z-d*r)-1)
        if lo>hi:
            return 'empty'
    return 'open'

def register(u,v,j,stats0):
    g = gcd(u,v)
    assert g>0 and (u//g)*v==(v//g)*u
    for i,(x,y) in enumerate(((u,v),(u//g,v//g))):
        stats0[i][stop(x,y,j,L)] += 1

def prefix(b,h,sets,cutoff=22000):
    product = prod(p**e for p,e in zip(S,h,strict=True))
    m = product.bit_length()
    target = Q(product,2**m)*(Q(128,121) if b else 1)
    upper = target*Q(delta+1,delta)
    budget = m-(22 if b else 16)
    entries, allowed = [], set()
    for p,c,kids in rows:
        if p>=cutoff or (b and (p+1)%11==0 and p not in (43,373)):
            continue
        if not any(p not in A for A in sets) or not allowed.issuperset(kids):
            continue
        allowed.add(p)
        entries.append((p,c,frozenset(kids)))

    # Exact fractions, separately from the integer rounding in the Lean file.
    prices = [[Q(cutoff,cutoff+1)**j * Q(R,R+1)**11 for j in range(budget+1)]]
    for p,c,_ in reversed(entries):
        tail = prices[-1]
        prices.append([min(q,Q(p,p+1)*tail[j-c]) if j>=c else q for j,q in enumerate(tail)])
    prices = [[(q.numerator*upper.denominator,q.denominator*upper.numerator)
               for q in a] for a in reversed(prices)]
    masks = tuple(frozenset(A) for A in sets)
    def search(initial,probe):
        stack = [(0,budget,1,1,frozenset(),initial)]
        visits = leaves = 0
        counters = [Counter(),Counter()]
        while stack:
            i,e,x,y,free,live = stack.pop()
            assert live
            visits += 1
            weight,divisor = prices[i][e]
            if x*target.denominator<=y*target.numerator or x*weight>y*divisor:
                continue
            if i==len(entries):
                leaves += 1
                if probe:
                    register(x*2**m*(121 if b else 1),y*product*(128 if b else 1),e+11,counters)
                continue
            p,c,kids = entries[i]
            stack.append((i+1,e,x,y,free,live))
            if c<=e and kids<=free:
                next_sets = tuple(A for A in live if p not in A)
                if next_sets:
                    stack.append((i+1,e-c,x*p,y*(p+1),(free-kids)|{p},next_sets))
        return visits,leaves,counters

    visits,leaves,stats = search(masks,True)
    if leaves==0:
        assert len(masks)==5
        single = [search((A,),False)[:2] for A in masks]
        assert all(n==0 for _,n in single)
        print('Individual mask visits',h,[v for v,n in single])
    return visits,leaves,stats

print('group visits leaves open_raw open_reduced disposition_after_reduction')
closed, simple, reduced = [], [], []
all_tests, short = Counter(), Counter()
totals = [0,0,0,0]
for i,case in enumerate(cases,1):
    visits,leaves,(raw,cancelled) = prefix(*case)
    assert [visits,leaves]==trial[i-1][5:7]
    assert leaves==sum(raw.values())==sum(cancelled.values())
    all_tests.update(cancelled)
    if not leaves:
        closed.append(i)
    else:
        for test,out in [(raw,simple),(cancelled,reduced)]:
            if set(test)<=set(('den','two')):
                out.append(i)
                if out is reduced:
                    short.update(test)
    counts = [visits,leaves,raw['open'],cancelled['open']]
    print(i,*counts,dict(sorted(cancelled.items())))
    totals = [x+y for x,y in zip(totals,counts,strict=True)]
assert closed==[1,3]
assert simple==[2,4,6,7,14,15,16,18,20,22]
assert reduced==[2,4,6,7,10,11,14,15,16,18,20,22]
assert totals == [901612,72030,15364,9297]
assert all_tests==dict(den=20594,two=39337,empty=2802,open=9297)
assert short==dict(den=157,two=81)
print('Totals',*totals)
print('Counts for the twelve groups',dict(sorted(short.items())))
print('Zero terminal selections',closed)
print('Forecast using the denominator and two-tier tests with positive terminal counts')
print('Without cancellation',simple)
print('After cancellation',reduced)
