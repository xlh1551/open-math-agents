"""Check the vector partition and replay the 12 decisions with exact rational comparisons."""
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
D = 1 << 500
B = 1 << 62
levels = [(k, ((1564160*16 >> k)-70)//16) for k in range(15,7,-1)]

def tier(u,v,j,L):
    for k,H in levels:
        if u>2**H:
            continue
        if j<=k:
            return 'den'
        exp = min(120,(H-max(1,(u-1).bit_length()))//(j-k))
        if exp<0:
            continue
        radius = 1<<exp
        c = j-k-1
        if radius<max(L,k+1) or c>L+1:
            continue
        assert u*radius**(j-k)<=2**H
        left = Q(L+1-c,L+1)*Q(radius-k-1,radius)
        if left > Q(v,u)*Q(D+1,D):
            assert (L+1-c)*(radius-k-1)*u*D > (L+1)*radius*v*(D+1)
            return 'two'
    return 'open'

def terminals(group):
    low,h,sets = cases[group-1]
    product = prod(p**e for p,e in zip(S,h,strict=True))
    m = product.bit_length()
    a,d = product*(128 if low else 1), (1<<m)*(121 if low else 1)
    budget = m-(22 if low else 16)
    allowed = set()
    entries = []
    for p,c,C in rows:
        if p>=L or (low and (p+1)%11==0 and p not in (43,373)):
            continue
        if any(p not in A for A in sets) and allowed.issuperset(C):
            entries.append((p,c,frozenset(C)))
            allowed.add(p)
    z = Q(R,R+1)**11
    suffix = [[int(B*z*Q(L,L+1)**i) for i in range(budget+1)]]
    for p,c,_ in reversed(entries):
        xs = suffix[-1]
        suffix.append([min(n,xs[i-c]*p//(p+1)) if c<=i else n for i,n in enumerate(xs)])
    suffix.reverse()
    stack = [(0,1,1,budget,frozenset(),sets)]
    leaves = []
    count = 0
    while stack:
        i,x,y,e,F,M = stack.pop()
        count += 1
        u,v = x*d,y*a
        if u<=v or u*suffix[i][e]*D>v*B*(D+1):
            continue
        if i==len(entries):
            leaves.append((u,v,e+11,F))
            continue
        p,c,C = entries[i]
        stack.append((i+1,x,y,e,F,M))
        if c<=e and C<=F:
            live = [A for A in M if p not in A]
            if live:
                stack.append((i+1,x*p,y*(p+1),e-c,(F-C)|{p},live))
    return count,leaves

def main():
    import re
    vectors = {}
    for file in here.glob('Oleander53*.lean'):
        for index,branch,h in re.findall(r'theorem olx_g(\d+) : ∀ z ∈ mmx(Low|High)Groups, z.1 = (\([0-9,]+\))',file.read_text()):
            group = int(index)
            assert group not in vectors
            assert cases[group-1][:2] == (int(branch=='Low'),literal_eval(h))
            vectors[group] = literal_eval(h)
    assert sorted(vectors)==[2,4,6,7,10,11,14,15,16,18,20,22]
    src = (here/'Oleander53Complete.lean').read_text()
    residual = src.split('if b then ')[1].split('variable')[0].strip().split('else')
    for b,text in zip((1,0),residual,strict=True):
        assert literal_eval(text.strip())==[h for i,(branch,h,_) in enumerate(cases,1)
                                   if b==branch and i not in vectors and i not in (1,3)]
    total = Counter()
    print('group visits leaves denominator price missed_without_cancellation')
    for i in sorted(vectors):
        visits, leaves = terminals(i)
        stats = Counter()
        lost = 0
        for u,v,j,F in leaves:
            q = Q(v,u)
            stats[tier(q.denominator,q.numerator,j,L)] += 1
            lost += tier(u,v,j,L)=='open'
        assert not stats['open'] and leaves
        print(i,visits,len(leaves),stats['den'],stats['two'],lost)
        total.update(stats)
        total.update(visits=visits,lost=lost)
    assert total['den']==157 and total['two']==81 and total['lost']==4
    print('Totals',total['visits'],total['den']+total['two'],total['den'],total['two'],total['lost'])

if __name__=='__main__':
    main()
