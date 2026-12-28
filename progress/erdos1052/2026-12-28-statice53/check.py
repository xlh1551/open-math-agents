"""Audit Statice53's two prefix trees, splits and complete 22000 catalogue.
Only the pinned Myrtle53 and Selago53 Lean data files are required.
"""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import prod,gcd,factorial,isqrt
from pathlib import Path
import re,sys

if not __debug__:
    raise RuntimeError('Enable assertions')
here = Path(__file__).resolve().parent
root = Path(sys.argv[1]) if len(sys.argv)>1 else here.parent
S = (11,17,19,53,79)
L,B,D,B100 = 22000,2**62,2**500,factorial(100)
levels = [(k,(1564160*16//2**k-70)//16) for k in range(15,7,-1)]
assert [v for k,v in levels]==[43,91,186,377,759,1523,3050,6105]

def read(tag,suffix,digest):
    pkg = tag.lower()+'53'
    folder = root/('2026-12-28-'+pkg)
    if not folder.is_dir():
        folder = root/pkg
    data=(folder/(tag+'53'+suffix+'.lean')).read_bytes()
    assert sha256(data).hexdigest()==digest
    return data.decode()
def local(suffix):
    return (here/('Statice53'+suffix+'.lean')).read_text()
def definition(text,name):
    return literal_eval(text.split('def '+name+' : ')[1].split(':=',1)[1].split('\ndef ')[0].strip())
myrtle=read('Myrtle','Data','5669fe204d9608cb9eb3481480d229ab77baedf4323fdbafd88fd3a7961c2abf')
high=read('Selago','High','5162e7398ab2d1164c2dd8c309fd44cd3daea8ec3c0b9b3e5c3ccd06be8a98a1')
old=definition(myrtle,'myxUniverse')
assert len(old)==153
groups={literal_eval(raw):name for raw,name in re.findall(r'\((\([0-9, ]+\)),(sgoHigh\d+)\)',high)}
assert len(groups)==89
def masks(h,name):
    assert groups[h]==name
    text=high.split('def '+name+' : List (List ℕ) := ')[1].split('\n\n')[0]
    return list(map(frozenset,literal_eval(text)))

# Check the generated data by an independent prime factor sieve.
data=local('Data')
universe=definition(data,'stxUniverse')
divisors=definition(data,'stxDivs')
P=definition(data,'stxP')
factor=list(range(L+1))
for p in range(2,isqrt(L)+1):
    if factor[p]==p:
        for j in range(p*p,L+1,p):factor[j]=p
def powers(n):
    result=Counter()
    while n>1:
        result[factor[n]]+=1
        n//=factor[n]
    return result
def catalogue(skip):
    found={}
    for p in range(7,L,6):
        if p in S or p in skip or factor[p]!=p:continue
        f=powers(p+1)
        children=sorted(f.keys()-set(S)-{2})
        if all(q in found and f[q]==1 for q in children):
            found[p]=(p,f[2],children)
    return list(found.values())
assert [row for row in old if row[0]<L]==catalogue({7,31})
assert universe==catalogue(set()) and len(universe)==242
keys={p for p,c,C in universe}
assert {7,31}<=keys and prod(keys)==P
assert all(factor[p]==p and p>=2 for p in divisors)
bound=P*(2*prod(S))**15
candidates={6*(928*i+29*j+k)+1 for i in range(4) for j in range(32) for k in range(29)}
assert {p for p in candidates if p<L}==set(range(1,L,6))
eligible={p for p in candidates if p<L and bound%(p+1)==0}
rejected=eligible-keys-{1}
assert eligible-rejected-{1}==keys
assert all(any(d<p and p%d==0 for d in divisors) for p in rejected)
print('Universal catalogue',len(keys),'rows,',P.bit_length(),'product bits,',
      len(divisors),'divisors for',len(rejected),'composites')

def search(rows,h,masks,fuel):
    # Use the actual integer endpoints and outward-rounded suffix table.
    a = prod(p**i for p,i in zip(S,h,strict=True))
    bits = a.bit_length()
    d,slots = 2**bits,bits-16
    assert 16<=bits<=66
    seen = set()
    items = []
    for p,c,kids in rows:
        assert (p+1)%(2**(c+1))==2**c and all(q<p and (p+1)%q==0 for q in kids)
        if p<L and all(q in seen for q in kids) and any(p not in A for A in masks):
            seen.add(p)
            items.append((p,c,frozenset(kids)))
    far = Q(2**28,2**28+1)**11
    cells = [[int(B*far*Q(L,L+1)**e) for e in range(51)]]
    for p,c,_ in reversed(items):
        nxt = cells[-1]
        cells.append([min(x,nxt[e-c]*p//(p+1)) if c<=e else x for e,x in enumerate(nxt)])
    cells.reverse()
    stats = Counter()
    weights = {}
    def advance(u,v,j,F,low,fuel):
        assert u>v>0 and j>=0 and low>=L
        stats['states'] += 1
        cuts = []
        for k,H in levels:
            if u>2**H:continue
            if j<=k:return
            shift = min(120,(H-(u-1).bit_length())//(j-k))
            R = 2**shift
            if R<low:continue
            assert u*R**(j-k)<=2**H
            c = j-k-1
            y = u*D*(R-k-1)
            if (low+1-c)*y>(low+1)*R*v*(D+1):return
            if u*D*(R-j)>v*(D+1)*R:
                top = min(R,c*y//(y-v*(D+1)*R))
                cuts.append((max(low,v//(u-v)+1),top,c))
        assert cuts
        if any(lo>=top or c==0 for lo,top,c in cuts):return
        assert fuel>0
        stats['scans'] += 1
        lo,top,c = cuts[0]
        factors = sorted(set(S)|F)
        stack = [(2**i,i,0) for i in range(1,c+1) if 2**i<=top]
        while stack:
            x,i,start = stack.pop()
            stats['products'] += 1
            if x>lo and x%6==2 and gcd(x-1,B100)==1:
                p = x-1
                new = {q for q in F if x%q}|{p}
                g = gcd(u*p,v*x)
                advance(u*p//g,v*x//g,j-i,new,x,fuel-1)
            for t in range(start,len(factors)):
                q = factors[t]
                if x*q>top:break
                stack.append((x*q,i,t+int(q not in S)))
    def visit(i,e,x,y,F,live,path):
        stats['nodes'] += 1
        weight = 1
        if y*a<x*d and x*cells[i][e]*d*D<=y*B*a*(D+1):
            if i==len(items):
                stats['leaves'] += 1
                before = 24*stats['states']+stats['products']
                g = gcd(x*d,y*a)
                advance(x*d//g,y*a//g,e+11,F,L,fuel)
                weight += 24*stats['states']+stats['products']-before
            else:
                p,c,kids = items[i]
                weight += visit(i+1,e,x,y,F,live,path+'0')
                keep = [A for A in live if p not in A]
                if c<=e and kids<=F and keep:
                    weight += visit(i+1,e-c,x*p,y*(p+1),(F-kids)|{p},keep,path+'1')
        weights[path] = weight
        return weight
    visit(0,slots,1,1,set(),masks,'')
    return (len(items),*(stats[k] for k in ('nodes','leaves','states','scans','products'))),weights

def audit_paths(weights):
    # Decode the reverse-order path literals and each exact projection used in the proof.
    refs = {}
    spent = []
    for file in sorted(here.glob('Statice53[ABCD].lean')):
        body = file.read_text()
        name, = re.findall(r'^theorem (stx_bin_\d+) :',body,re.M)
        paths = []
        for raw in re.findall(r'stxPart \[([truefals,]+)\] = true',body):
            bits = raw.split(',')
            assert set(bits)<={'true','false'}
            paths.append(''.join('1' if b=='true' else '0' for b in reversed(bits)))
        assert paths
        spent.append(sum(weights.get(p,1) for p in paths))
        for i,p in enumerate(paths):
            ref = name + '.2'*i + ('.1' if i+1<len(paths) else '')
            assert ref not in refs
            refs[ref] = p
    body = (here/'Statice53First.lean').read_text()
    term = body.split('theorem stx_root : stxPart [] = true :=')[1].split('theorem stx_test74')[0]
    tokens = iter(term.replace('(',' ( ').replace(')',' ) ').split())
    def descend(path):
        token = next(tokens)
        if token=='(':
            assert next(tokens)=='stx_join'
            descend(path+'0')
            descend(path+'1')
            assert next(tokens)==')'
        else:
            assert refs.pop(token)==path
    count = len(refs)
    descend('')
    assert not refs and next(tokens,None) is None
    print('Group 74 verified paths',count,'in',len(spent),'parts, estimated work',*spent)

a=(3,1,3,2,4)
b=(3,2,3,2,3)
assert literal_eval(local('A').split('def stx74 : ChvVector := ')[1].splitlines()[0])==a
A=masks(a,'sgoHigh74')
C=masks(b,'sgoHigh75')
assert len(A)==10 and len(C)==2
assert all({7,31}<=F for F in A)
assert all(7 not in F and 31 in F for F in C)
assert 'paeCheck paePlain 2 false stx74 sgoHigh74 = true' in local('First')
assert 'stxCheck paePlain 1 false sldxExcept sgoHigh75 = true' in local('Run')
first,weights=search(old,a,A,2)
assert first==(62,38415,1562,1621,22,2754)
audit_paths(weights)
second,weights=search(universe,b,C,1)
assert second==(109,28149,454,468,8,773)
print('Group, rows, prefix visits, leaves, continuation states, scans, smooth products')
print(74,*first)
print(75,*second)
def bits(h):
    return prod(p**e for p,e in zip(S,h,strict=True)).bit_length()
# Read the final list and recompute its two implications on the high groups
# left by the seven charge-three exclusions of the preceding release.
skip={73,76,80,81,82,83,84}
pairs={(h,bits(h)) for h,name in groups.items() if h[0]==3 and int(name[7:]) not in skip}
assert len(pairs)==5 and (a,64) in pairs and (b,62) in pairs
left=pairs-{(a,64)}
assert all(2<=h[1] and m<=62 for h,m in left)
left.remove((b,62))
expected=literal_eval(local('Complete').split('def stxLast : List (ChvVector × ℕ) :=')[1].split('\n\n')[0].strip())
assert left==set(expected) and len(expected)==3
assert all(h[1]==3 and m<=61 for h,m in left)
print('Remaining charge-three pairs',expected)
