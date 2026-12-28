"""Independent charge-three prefix, continuation and path audit.
The default layout has Myrtle53 and Selago53 in sibling release folders.
"""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import prod, gcd, factorial
from pathlib import Path
import re, sys

if not __debug__:
    raise RuntimeError('Enable assertions')
here = Path(__file__).resolve().parent
tag=77
stage,p,filtername,fuel,count,parts,target,expected={
    77:('Stellaria','stlr','pnxFermat',3,19,11,47500,(73,126433,5195,7751,794,140597)),
    78:('Stipa','stpa','paePlain',3,19,13,45500,(85,238421,7694,10081,719,99574)),
    79:('Succisa','sccx','pnxFermat',5,28,30,48500,(71,284230,15550,25942,3294,538934))
}[tag]
S = (11,17,19,53,79)
L,B,D,B100 = 22000,2**62,2**500,factorial(100)
levels = [(k,(1564160*16//2**k-70)//16) for k in range(15,7,-1)]
assert [v for k,v in levels]==[43,91,186,377,759,1523,3050,6105]

def read(root,tag,suffix,digest):
    pkg = tag.lower()+'53'
    folder = root/('2026-12-28-'+pkg)
    if not folder.is_dir():
        folder = root/pkg
    raw = (folder/(tag+'53'+suffix+'.lean')).read_bytes()
    assert sha256(raw).hexdigest()==digest
    return raw.decode()

def parents(root):
    rows = read(root,'Myrtle','Data','5669fe204d9608cb9eb3481480d229ab77baedf4323fdbafd88fd3a7961c2abf')
    rows = literal_eval(rows.split('def myxUniverse : List MyxRow := ')[1].split('\ndef ')[0].strip())
    assert len(rows)==153 and [p for p,c,C in rows]==sorted(set(p for p,c,C in rows))
    high = read(root,'Selago','High','5162e7398ab2d1164c2dd8c309fd44cd3daea8ec3c0b9b3e5c3ccd06be8a98a1')
    tail = {}
    for raw,name in re.findall(r'\((\([0-9, ]+\)),(sgoHigh\d+)\)',high):
        h = literal_eval(raw)
        k=int(name[7:])
        if k in (77,78,79):
            m = high.split('def '+name+' : List (List ℕ) := ')[1].split('\n\n')[0]
            tail[k] = h,list(map(frozenset,literal_eval(m)))
    assert len(tail)==3 and sum(len(pool) for h,pool in tail.values())==66
    return rows,tail

def search(rows,h,masks):
    # Use the actual integer endpoints and outward-rounded suffix table.
    a = prod(p**i for p,i in zip(S,h,strict=True))
    bits = a.bit_length()
    d,slots = 2**bits,bits-16
    assert 16<=bits<=66 and all({7,31}<=A for A in masks)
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
            if x>lo and x%6==2 and gcd(x-1,B100)==1 and (filtername=='paePlain' or pow(2,x-2,x-1)==1):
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

# Verify every projection, both child directions at every join and the
# correspondence between the action literals and their reversed path.
def audit(weights):
    refs={}
    work=[]
    files=sorted(here.glob(stage+'53Part*.lean'))
    assert len(files)==parts
    for i,file in enumerate(files):
        text=file.read_text()
        name=f'{p}_bin_{i:02d}'
        assert file.name==f'{stage}53Part{i:02d}.lean'
        clauses=text.split('theorem '+name+' :')[1].split(' := by\n  decide +kernel')[0]
        raw=clauses.strip().split(' ∧\n    ')
        paths=[]
        for clause in raw:
            body=re.fullmatch(p+r'Part \[([truefals,]+)\] = true',clause)
            assert body
            bits=body[1].split(',')
            assert set(bits)<={'true','false'}
            paths.append(''.join('1' if bit=='true' else '0' for bit in reversed(bits)))
        assert 1<=len(paths)<=20
        work.append(sum(weights.get(path,1) for path in paths))
        for j,path in enumerate(paths):
            ref=name+'.2'*j+('.1' if j+1<len(paths) else '')
            assert ref not in refs
            refs[ref]=path
    term=finish.split('theorem '+p+'_root : '+p+'Part [] = true :=')[1].split('theorem '+p+'_test')[0]
    tokens=iter(term.replace('(',' ( ').replace(')',' ) ').split())
    def visit(path):
        token=next(tokens)
        if token=='(':
            assert next(tokens)==p+'_join'
            visit(path+'0')
            visit(path+'1')
            assert next(tokens)==')'
        else:
            assert refs.pop(token)==path
    size=len(refs)
    visit('')
    assert not refs and next(tokens,None) is None
    assert max(work)<=target
    print(size,'paths,',parts,'batches, peak estimated work',max(work))

root=Path(sys.argv[1]) if len(sys.argv)>1 else here.parent
rows,tail=parents(root)
first=(here/(stage+'53Part00.lean')).read_text()
finish=(here/(stage+'53Complete.lean')).read_text()
name='sgoHigh'+str(tag)
h=literal_eval(first.split('def '+p+'Vector : ChvVector := ')[1].splitlines()[0])
assert h==tail[tag][0] and h[:2]==(3,3)
assert 'sliReady ('+p+'Vector,'+name+')' in first
assert 'olvWrap false '+p+f'Vector (paeRun false {filtername} {fuel} 22000)' in first
assert 'pnxPart '+p+'Finish false '+p+'Vector '+name+' path' in first
assert f'paeCheck {filtername} {fuel} false {p}Vector {name} = true' in finish
assert f'(v := {p}Vector) (M := {name}) (more := {filtername}) (f := {fuel})' in finish
masks=tail[tag][1]
assert len(masks)==count
stats,weights=search(rows,h,masks)
assert stats==expected
print('Group',tag,h,'masks',count,'filter',filtername,'fuel',fuel)
print('Rows, visits, leaves, states, scans, products')
print(*stats)
audit(weights)
def index(h):
    return prod(q**i for q,i in zip(S,h,strict=True)).bit_length()
remain=[(tail[k][0],index(tail[k][0])) for k in sorted(tail) if k>tag]
if tag==77:
    assert literal_eval(finish.split('def stlrLast : List (ChvVector × ℕ) := ')[1].splitlines()[0])==remain
    assert all(v[2]>=3 and m in (58,59) for v,m in remain)
elif tag==78:
    last=literal_eval(finish.split('def stpaLast : ChvVector := ')[1].splitlines()[0])
    assert remain==[(last,58)]
    assert all({7,31,37,43,67}<=A for A in tail[79][1])
else:
    assert not remain and index(h)==58
print('Remaining charge-three pairs',remain)
