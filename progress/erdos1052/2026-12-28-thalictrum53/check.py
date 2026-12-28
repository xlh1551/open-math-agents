"""Independent audit of the Thalictrum53 families and both path trees.
The transfer from forest hypotheses is checked in Lean.
"""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import prod, gcd, factorial
from pathlib import Path
import re,sys
if not __debug__:raise RuntimeError('Enable assertions')
here=Path(__file__).resolve().parent
root=Path(sys.argv[1]) if len(sys.argv)>1 else here.parent
def read(package,file,digest):
    for d in [root/package,*sorted(root.glob('20??-??-??-'+package),reverse=True)]:
        if not (d/file).is_file():continue
        data=(d/file).read_bytes()
        assert sha256(data).hexdigest()==digest
        return data.decode()
    raise FileNotFoundError(file)
S=(11,17,19,53,79)
L,B,D,B100=22000,2**62,2**500,factorial(100)
levels=[(k,(1564160*16//2**k-70)//16) for k in range(15,7,-1)]
assert [H for k,H in levels]==[43,91,186,377,759,1523,3050,6105]
parts,target,fuel=4,45000,3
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

# Verify every projection, both child directions at every join and the
# correspondence between the action literals and their reversed path.
def audit(weights):
    refs={}
    work=[]
    files=sorted(here.glob(stage+'Part*.lean'))
    assert len(files)==parts
    for i,file in enumerate(files):
        text=file.read_text()
        name=f'{p}_bin_{i:02d}'
        assert file.name==f'{stage}Part{i:02d}.lean'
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

universe=read('myrtle53','Myrtle53Data.lean','5669fe204d9608cb9eb3481480d229ab77baedf4323fdbafd88fd3a7961c2abf')
rows=literal_eval(universe.split('def myxUniverse : List MyxRow := ')[1].split('\ndef ')[0].strip())
assert len(rows)==153
high=read('selago53','Selago53High.lean','5162e7398ab2d1164c2dd8c309fd44cd3daea8ec3c0b9b3e5c3ccd06be8a98a1')
primary={}
for raw,name in re.findall(r'\((\([0-9, ]+\)),(sgoHigh\d+)\)',high):
    h=literal_eval(raw)
    if h not in ((1,3,6,2,1),(1,7,2,1,2)):continue
    masks=literal_eval(high.split('def '+name+' : List (List ℕ) := ')[1].split('\n\n')[0])
    assert h not in primary
    primary[h]=(name,{})
    for i,A in enumerate(masks,1):
        assert len(set(A))==len(A)
        x=prod(q+1 for q in A)
        if any(x%q**d for q,d in zip(S,h,strict=True) if q%3==2):
            primary[h][1][i]=A
assert len(primary)==2
mods=['Rows','Table','Direct']+[k+f'Part{i:02d}' for k in 'CD' for i in range(4)]+['Complete']
parent='Teucrium53Complete'
text={}
for mod in mods:
    code=(here/('Thalictrum53'+mod+'.lean')).read_text()
    assert code.startswith('import '+parent+'\n')
    assert '#print axioms ' in code
    assert re.findall(r'^theorem (\w+)',code,re.M)==re.findall(r'^#print axioms (\w+)',code,re.M)
    text[mod]=code
    parent='Thalictrum53'+mod
finish=text['Complete']
assert 'def thlCases : List SliEntry := [thlA,thlB,thlC,thlD]' in text['Rows']
assert '∀ A ∈ z.2, teuCheck z.1 A = true →' in text['Rows']
assert 'teu_select D large cost ha' in finish
expected={'A':(42,431,6,6,0,0),'B':(61,3198,10,10,0,0),
          'C':(50,24095,1982,2983,253,41207),'D':(53,42019,2694,3660,220,32587)}
print('Plain fuel 3. Rows visits leaves states scans products')
for k in 'ABCD':
    p='thl'+k
    stage='Thalictrum53'+k
    h,lists=literal_eval(text['Rows'].split('def '+p+' : SliEntry := ')[1].splitlines()[0])
    group,required=primary[h]
    indices=[]
    for mask in lists:
        i=next(j for j,A in required.items() if A==mask)
        indices.append(i)
        del required[i]
    assert 'sliReady '+p+' := by' in text['Table']
    assert f'paeCheck paePlain 3 false {p}.1 {p}.2 = true' in (text['Direct'] if k in 'AB' else finish)
    totals,weights=search(rows,h,list(map(frozenset,lists)))
    assert totals==expected[k]
    print(k,group,indices,h,*totals)
    if k in 'CD':
        first=text[k+'Part00']
        assert 'olvWrap false '+p+'.1 (paeRun false paePlain 3 22000)' in first
        assert 'pnxPart '+p+'Finish false '+p+'.1 '+p+'.2 path' in first
        audit(weights)
assert not any(remaining for _,remaining in primary.values())
print('All five passing masks accounted for')
