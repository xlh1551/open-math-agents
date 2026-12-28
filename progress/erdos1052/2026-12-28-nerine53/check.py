"""Check rounded suffixes and reconstruct all unused children from each terminal selection."""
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

def prefix(b,h,sets):
    M = prod(p**e for p,e in zip(S,h,strict=True))
    m = M.bit_length()
    assert sum(h)==12 and m<=66
    U = Q(M,2**m) * (Q(128,121) if b else 1)
    upper = U*(1+Q(1,2**500))
    d = m-(22 if b else 16)
    assert 0<U<1 and d>=0 and U.denominator*R**(d+1)<=2**1494
    # For each exclusion set, a bit remains if the chosen primes avoid it.
    entries = []
    places = {}
    for p,c,kids in rows:
        if p>=L or (b and (p+1)%11==0 and p not in (43,373)):
            continue
        valid = sum(1<<i for i,mask in enumerate(sets) if p not in mask)
        if not valid or any(q not in places for q in kids):
            continue
        assert all(q<p for q in kids)
        places[p] = 1<<len(entries)
        entries.append((p,c,sum(places[q] for q in kids),valid))

    # Ignore availability and mask restrictions in lower bounds only.
    floors = [[Q(L,L+1)**j * Q(R,R+1)**11 for j in range(d+1)]]
    for p,c,_,_ in reversed(entries):
        tail = floors[-1]
        floors.append([min(z,Q(p,p+1)*tail[j-c]) if j>=c else z for j,z in enumerate(tail)])
    scale = 1<<62
    def down(x,p):
        return x*p//(p+1)
    fixed = scale
    for _ in range(11):
        fixed = down(fixed,R)
    last = [fixed]
    for _ in range(d):
        last.append(down(last[-1],L))
    rounded = [last]
    for p,c,_,_ in reversed(entries):
        tail = rounded[-1]
        rounded.append([min(z,down(tail[j-c],p)) if j>=c else z for j,z in enumerate(tail)])
    for exact,approx in zip(floors,rounded,strict=True):
        assert all(0<n and n*q.denominator<=q.numerator*scale for q,n in zip(exact,approx,strict=True))

    def search(bounds,check):
        todo = [(0,d,1,1,0,(1<<len(sets))-1,0)]
        found = {}
        visits = 0
        while todo:
            i,j,num,den,free,masks,Y = todo.pop()
            visits += 1
            if num*U.denominator<=den*U.numerator:
                continue
            a,cross = bounds[i][j]
            if num*a>den*cross:
                continue
            if i==len(entries):
                assert Y not in found
                found[Y] = (free,masks,j)
                if check:
                    selected = [entries[t][0] for t in range(i) if Y>>t&1]
                    assert num==prod(selected) and den==prod(p+1 for p in selected)
                    assert sum(((p+1)&-(p+1)).bit_length()-1 for p in selected)==d-j
                    assert num*upper.denominator*L**j*R**11<=den*upper.numerator*(L+1)**j*(R+1)**11
                    # Recover children without using the cached row masks.
                    parents = Counter()
                    for p in selected:
                        shift = p+1
                        for q in (2,)+S:
                            while shift%q==0:
                                shift //= q
                        for q in selected:
                            if q>=p or shift==1:
                                break
                            if shift%q==0:
                                parents[q] += 1
                                shift //= q
                        assert shift==1
                    assert all(n==1 for n in parents.values())
                    assert free==sum(places[p] for p in selected if p not in parents)
                    assert masks==sum(1<<t for t,B in enumerate(sets) if set(selected).isdisjoint(B))
                continue
            p,c,need,valid = entries[i]
            todo.append((i+1,j,num,den,free,masks,Y))
            if c<=j and (need&free)==need and valid&masks:
                todo.append((i+1,j-c,num*p,den*(p+1),(free^need)|(1<<i),masks&valid,Y|(1<<i)))
        return visits,found

    from collections import Counter
    exact = [[(f.numerator*upper.denominator,f.denominator*upper.numerator)
              for f in row] for row in reversed(floors)]
    fixed = [[(n*upper.denominator,scale*upper.numerator) for n in row] for row in reversed(rounded)]
    v0,reference = search(exact,False)
    v1,approximation = search(fixed,True)
    assert approximation==reference
    return v0,v1,len(reference),sum(mask.bit_count() for _,mask,_ in reference.values())

totals = [0]*4
for i,(b,h,sets) in enumerate(cases,1):
    counts = prefix(b,h,sets)
    assert trial[i-1][5:7]==[counts[0],counts[2]]
    totals = [x+y for x,y in zip(totals,counts,strict=True)]
    print(i,'low' if b else 'high',h,*counts)
assert totals[0]==901612 and totals[2:]==[72030,204165]
print('Visits with exact and rounded bounds, leaves and compatible pairs',*totals)
print('Identical terminal selections, available children, masks and budgets for every group')
