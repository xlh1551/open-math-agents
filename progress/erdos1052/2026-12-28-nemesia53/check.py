"""Compare packed lower bounds with exact fractions and replay both integer cuts."""
from ast import literal_eval
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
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

B, T, delta = 1 << 62, 1 << 63, 1 << 500
budgets = range(51)

def pack(xs):
    assert len(xs)==51 and all(0<n<=B for n in xs)
    z = sum(x << (63*i) for i,x in enumerate(xs))
    assert all(z//T**i%T==x for i,x in enumerate(xs))
    return z

def cell(z,i):
    assert 0<=i<=50
    return (z >> (63*i)) & (T-1)

def bounds(entries):
    exact = [Q(L,L+1)**e * Q(R,R+1)**11 for e in budgets]
    zs = [pack([int(q*B) for q in exact])]
    for e in budgets:
        den = (L+1)**e * (R+1)**11
        num = B * L**e * R**11
        n = cell(zs[0],e)
        assert n*den <= num < (n+1)*den
    for p,c,_,_ in reversed(entries):
        prev = zs[-1]
        f = Q(p,p+1)
        exact = [min(t,f*exact[e-c]) if c<=e else t for e,t in enumerate(exact)]
        vals = []
        for e,q in enumerate(exact):
            skip = cell(prev,e)
            take = cell(prev,e-c)*p//(p+1) if c<=e else B
            vals.append(min(skip,take))
            assert vals[-1]*q.denominator<=q.numerator*B
        z = pack(vals)
        for e in budgets:
            n = cell(z,e)
            assert n <= cell(prev,e)
            if c<=e:
                assert n*(p+1) <= p*cell(prev,e-c)
            # Even a one-unit overstatement must violate a validator comparison.
            assert n+1 > cell(prev,e) or (c<=e and (n+1)*(p+1)>p*cell(prev,e-c))
        zs.append(z)
    return zs[::-1]

def check(b,h,sets):
    product = prod(p**e for p,e in zip(S,h,strict=True))
    m = product.bit_length()
    a = product * (128 if b else 1)
    d = 2**m * (121 if b else 1)
    initial = m-(22 if b else 16)
    assert 0<=initial<=50
    locations = {}
    full = []
    for p,c,kids in rows:
        viable = sum(1<<i for i,A in enumerate(sets) if p not in A)
        if viable and (not b or (p+1)%11 or p in (43,373)) and all(q in locations for q in kids):
            full.append((p,c,sum(locations[q] for q in kids),viable))
            locations[p] = 1 << (len(full)-1)
    assert all(x[0]<y[0] for x,y in zip(full,full[1:]))
    for p,c,kids in rows:
        if all(q in locations for q in kids) and any(p not in A for A in sets):
            if not b or (p+1)%11 or p in (43,373):
                assert p in locations
    entries = [row for row in full if row[0]<L]
    zs = bounds(entries)
    upper = Q(a,d)*Q(delta+1,delta)
    stack = [(0,initial,1,1,0,(1<<len(sets))-1)]
    visits = leaves = pairs = low = high = 0
    while stack:
        i,e,x,y,free,masks = stack.pop()
        visits += 1
        n = cell(zs[i],e)
        if x*d<=y*a:
            low += 1
            continue
        cut = y*B*(a*(delta+1)) < x*n*(d*delta)
        assert cut == (x*n*upper.denominator > y*B*upper.numerator)
        if cut:
            high += 1
            continue
        if i==len(entries):
            leaves += 1
            pairs += masks.bit_count()
            continue
        p,c,children,viable = entries[i]
        stack.append((i+1,e,x,y,free,masks))
        if c<=e and masks&viable and free&children==children:
            stack.append((i+1,e-c,x*p,y*(p+1),(free^children)|(1<<i),masks&viable))
    return len(entries),len(zs)*51,visits,low,high,leaves,pairs

counts = [0]*7
print('group rows cells visits lower_rejections upper_rejections leaves compatible_pairs')
for i,(b,h,sets) in enumerate(cases,1):
    stats = check(b,h,sets)
    assert [stats[0],stats[2],stats[5]] == [trial[i-1][j] for j in (3,5,6)]
    counts = [x+y for x,y in zip(counts,stats,strict=True)]
    print(i,*stats)
assert counts[2]==901612 and counts[-2:]==[72030,204165]
print('total',*counts)
