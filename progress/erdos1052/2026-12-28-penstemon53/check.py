"""Reconstruct the complete group 8 partition and every reuse edge from source."""
from ast import literal_eval
from math import gcd
from collections import Counter
from hashlib import sha256
from pathlib import Path
from re import findall, fullmatch
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent

def sibling(pkg):
    p=here.parent/('2026-12-28-'+pkg)
    return p if p.is_dir() else here.parent/pkg

pilot = sibling('passiflora53')
src = pilot/'check.py'
assert sha256(src.read_bytes()).hexdigest() == "316f5960db159ec1c2c7e2149f5d35ae47d5018812a2504d6eb1e6d51b2e0df0"
arith=run_path(str(src))
run=arith['run']
dirs=[pilot,sibling('pelargonium53'),here]
source='\n'.join(p.read_text() for d in dirs for p in sorted(d.glob('*.lean')) if p.name!='KernelReplay.lean')

keys={}
for n,v in findall(r'def psf08_k(\d+) : PnxKey :=\s*(\([^\n]+\))',source):
    n=int(n)
    f,l,j,u,v,J=literal_eval(v)
    assert n not in keys and J==sorted(set(J),reverse=True)
    keys[n]=(f,l,j,u,v,tuple(J))
assert len(keys)==len(set(keys.values()))==45

paths={}
joins={}
uses={}
names=findall(r'theorem psf08_t(\d+) : (.+?) :=\n((?:  [^\n]+\n)+)',source)
for n,goal,proof in names:
    n=int(n)
    assert n not in paths and n not in uses and n not in joins
    if n in keys:
        assert goal==f'pnxDone true psf08_k{n:05} = true'
    else:
        m=fullmatch(r'pnxPiece true \(ppvVector true\) \(ppvMasks true\) \[([a-z,]*)\] = true',goal)
        assert m,goal
        paths[n]=tuple(reversed(m[1].split(','))) if m[1] else ()
        assert set(paths[n])<={'true','false'}
    if proof.strip().startswith('pnx_join'):
        a,b=map(int,findall(r'psf08_t(\d+)',proof))
        assert a<n and b<n and n in paths
        joins[n]=(a,b)
    else:
        uses[n]=list(map(int,findall(r'pnx_cons psf08_t(\d+)',proof)))
        assert all(k<n and k in keys for k in uses[n])
assert len(names)==len(joins)+len(uses)==194
assert sorted(paths.keys()|keys.keys())==list(range(194))
assert len(joins)==74 and len(paths)==149 and paths[193]==()
assert sorted(i for pair in joins.values() for i in pair)==sorted(set(paths)-{193})
assert sorted(i for refs in uses.values() for i in refs)==sorted(keys)
for n,(a,b) in joins.items():
    assert paths[a]==paths[n]+('false',) and paths[b]==paths[n]+('true',)

def prefix(n):
    arith['path'][:]=paths[n]
    return arith['prefix']()
roots={i:prefix(i) for i in paths if i not in joins}
assert Counter(s for v in roots.values() for s in v)==Counter(prefix(193))
assert sum(map(len,roots.values()))==1444
print('keys paths joins leaves')
print(len(keys),len(roots),len(joins),len(prefix(193)))

ore=arith['ore']
prev=arith['prev']

def partition(roots,refs):
    known={keys[i]:i for i in refs}
    hits=Counter()
    stats=Counter()
    def descend(state):
        if state in known:
            hits[known[state]]+=1
            return
        f,L,j,u,v,J=state
        stats['states']+=1
        if ore['tier'](u,v,j,L)!='open':
            return
        lo,top,c=next(ore['windows'](L,j,u,v))
        if top<=lo or not c:
            return
        assert f>0
        total,pairs=prev['products'](lo,top,c,frozenset(J))
        stats['products']+=total
        for x,i in pairs:
            if x%6!=2 or x%11==0: continue
            p=x-1
            if gcd(p,prev['B100'])!=1 or pow(2,p-1,p)!=1: continue
            m,b,a,d,T=ore['child'](u,v,j,frozenset(J),p,i)
            after=(p,)+tuple(q for q in J if x%q)
            assert frozenset(after)==T
            descend((f-1,m,b,a,d,after))
    for root in roots:
        descend(root)
    assert hits==Counter(refs)
    return stats

total=Counter()
for n,refs in sorted(uses.items()):
    states=[keys[n]] if n in keys else roots[n]
    total+=partition(states,refs)
# A cut appears in exactly one task and must match once with all other cuts active.
# Expanding every key once therefore restores exactly the entire search.
assert total==run(prefix(193))==Counter(states=10069,products=1275350)
print('continuation_states original_products full_key_hits')
print(total['states'],total['products'],sum(map(len,uses.values())))
