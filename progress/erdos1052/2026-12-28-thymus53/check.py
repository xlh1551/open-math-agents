"""Replay the index 60 arithmetic and audit the actual Lean inputs and joins.
Use python3 -B check.py [ROOT] with the adjacent releases below ROOT.
This checks finite data and search arithmetic. Lean verifies the transfer.
"""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import prod,gcd,factorial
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
def universe(pkg,mod,key,digest,n):
    code=read(pkg,mod+'.lean',digest)
    rows=literal_eval(code.split('def '+key+' : List MyxRow := ')[1].split('\ndef ')[0].strip())
    assert len(rows)==n and [p for p,c,kids in rows]==sorted({p for p,c,kids in rows})
    for p,c,kids in rows:
        assert c>0 and (p+1)%(2**(c+1))==2**c
        assert all(q<p and q not in S for q in kids) and len(set(kids))==len(kids)
        x=2**c*prod(kids)
        assert (p+1)%x==0
        r=(p+1)//x
        for q in S:
            while r%q==0:r//=q
        assert r==1
    return rows
rows=universe('statice53','Statice53Data','stxUniverse','8d8b32f461ea4587f292a945303210a5b1adf1f8ad8b42a4d669fbded7504df7',242)
small=universe('myrtle53','Myrtle53Data','myxUniverse','5669fe204d9608cb9eb3481480d229ab77baedf4323fdbafd88fd3a7961c2abf',153)
transfer=read('swertia53','Swertia53Transfer.lean','dba37cfef71eb24fddecf5535aab1ca5ac0e93e9471200972b954d4366567e4a')
assert 'if b then M.map (fun A => 31 :: A) else M' in transfer
primary={}
for tag,digest in [('Low','ce55f5d3804b0a445195535400992126b9c086ed7c21774ba3f384877d5b635a'),
                   ('High','5162e7398ab2d1164c2dd8c309fd44cd3daea8ec3c0b9b3e5c3ccd06be8a98a1')]:
    text=read('selago53','Selago53'+tag+'.lean',digest)
    groups=re.findall(r'\((\([0-9, ]+\)),(sgo'+tag+r'\d+)\)',text)
    assert len(groups)==(53 if tag=='Low' else 89)
    for raw,name in groups:
        h=literal_eval(raw)
        p,q,r,s,t=h
        assert sum(h)==13
        if prod(a**i for a,i in zip(S,h,strict=True)).bit_length()!=60:continue
        if p>2 or (tag=='Low' and p>1) or q>7 or r>6 or t<1:continue
        masks=literal_eval(text.split('def '+name+' : List (List ℕ) := ')[1].split('\n\n')[0])
        key=tag[0]+name[-2:]
        assert key not in primary
        primary[key]=h,{}
        for i,A in enumerate(masks,1):
            assert len(set(A))==len(A)
            x=prod(q+1 for q in A)
            if any(x%q**d for q,d in zip(S,h,strict=True) if q%3==2):
                primary[key][1][i]=A
assert {k:len(t[1]) for k,t in primary.items()}=={'L23':44,'L45':6,'H23':2,'H44':2,'H50':3,'H65':1,'H70':30}
def catalogue(low,masks,source):
    seen=set()
    kept=[]
    for p,c,kids in source:
        if p>=L or (low and (p+1)%11==0 and p not in (43,373)):continue
        if all(q in seen for q in kids) and any(p not in A for A in masks):
            seen.add(p)
            kept.append((p,c,kids))
    return kept
def search(h,low,lists,split):
    a=prod(p**i for p,i in zip(S,h,strict=True))*(128 if low else 1)
    d,slots=2**60*(121 if low else 1),38 if low else 44
    masks=[frozenset(([31] if low else [])+A) for A in lists]
    items=catalogue(low,masks,rows)
    if split:assert items==catalogue(low,masks,small)
    far=Q(2**28,2**28+1)**11
    cells=[[int(B*far*Q(L,L+1)**e) for e in range(51)]]
    for p,c,_ in reversed(items):
        nxt=cells[-1]
        cells.append([min(x,nxt[e-c]*p//(p+1)) if c<=e else x for e,x in enumerate(nxt)])
    cells.reverse()
    stats=Counter(masks=len(masks),rows=len(items))
    weights={}
    def advance(u,v,j,F,lo,fuel):
        assert u>v>0 and j>=0 and lo>=L
        stats['states']+=1
        cuts=[]
        for k,H in levels:
            if u>2**H:continue
            if j<=k:return
            shift=min(120,(H-(u-1).bit_length())//(j-k))
            R=2**shift
            if R<lo:continue
            assert u*R**(j-k)<=2**H
            c=j-k-1
            y=u*D*(R-k-1)
            if (lo+1-c)*y>(lo+1)*R*v*(D+1):return
            if u*D*(R-j)>v*(D+1)*R:
                top=min(R,c*y//(y-v*(D+1)*R))
                cuts.append((max(lo,v//(u-v)+1),top,c))
        assert cuts
        if any(b>=top or c==0 for b,top,c in cuts):return
        assert fuel>0
        stats['scans']+=1
        bottom,top,c=cuts[0]
        factors=sorted(set(S)|F)
        stack=[(2**i,i,0) for i in range(1,c+1) if 2**i<=top]
        while stack:
            x,i,start=stack.pop()
            stats['products']+=1
            if x>bottom and x%6==2 and (not low or x%11) and gcd(x-1,B100)==1:
                p=x-1
                if pow(2,p-1,p)==1:
                    new={q for q in F if x%q}|{p}
                    g=gcd(u*p,v*x)
                    advance(u*p//g,v*x//g,j-i,new,x,fuel-1)
            for t in range(start,len(factors)):
                q=factors[t]
                if x*q>top:break
                stack.append((x*q,i,t+int(q not in S)))
    def visit(i,e,x,y,F,live,path):
        stats['visits']+=1
        weight=1
        if y*a<x*d and x*cells[i][e]*d*D<=y*B*a*(D+1):
            if i==len(items):
                stats['leaves']+=1
                before=24*stats['states']+stats['products']
                g=gcd(x*d,y*a)
                advance(x*d//g,y*a//g,e+11,F,L,6)
                weight+=24*stats['states']+stats['products']-before
            else:
                p,c,kids=items[i]
                weight+=visit(i+1,e,x,y,F,live,path+'0')
                keep=[A for A in live if p not in A]
                if c<=e and set(kids)<=F and keep:
                    weight+=visit(i+1,e-c,x*p,y*(p+1),(F-set(kids))|{p},keep,path+'1')
        weights[path]=weight
        return weight
    visit(0,slots,1,1,set(),masks,'')
    return stats,weights
def chain(pkg,mods,parent):
    assert {f.stem for f in here.glob(pkg+'*.lean')}=={pkg+m for m in mods}
    files={}
    claims=[]
    for m in mods:
        source=(here/(pkg+m+'.lean')).read_text()
        assert re.findall(r'^import (\S+)',source,re.M)==[parent]
        names=re.findall(r'^theorem (\w+)',source,re.M)
        assert names and names==re.findall(r'^#print axioms (\w+)',source,re.M)
        files[m]=source
        claims+=names
        parent=pkg+m
    assert len(set(claims))==len(claims)
    print(pkg,len(files),'modules,',len(claims),'theorems')
    return files
def audit(k,p,parts,weights,goal,b):
    refs={}
    work=[]
    first=text[k+'Part00']
    M=f'(swxMasks {b} {p}.2)'
    assert f'stxCatalogue {b} {M} = nrxRows 22000 (nmxCatalogue {b} {M}) := by\n  decide +kernel' in first
    assert f'pnxPiece {b} {p}.1 {M} path' in first
    assert f'pnx_join (b := {b}) (h := {p}.1) (M := {M}) (path := path) skip take' in first
    for i in range(parts):
        source=text[k+f'Part{i:02d}']
        name=f'{p}_bin_{i:02d}'
        clauses=source.split('theorem '+name+' :')[1].split(' := by\n  decide +kernel')[0]
        raw=clauses.strip().split(' ∧\n    ')
        paths=[]
        for clause in raw:
            body=re.fullmatch(p+r'Part \[([truefals,]+)\] = true',clause)
            assert body
            bits=body[1].split(',')
            assert set(bits)<={'true','false'}
            paths.append(''.join('1' if bit=='true' else '0' for bit in reversed(bits)))
        assert 1<=len(paths)<=18
        work.append(sum(weights.get(path,1) for path in paths))
        for j,path in enumerate(paths):
            ref=name+'.2'*j+('.1' if j+1<len(paths) else '')
            assert ref not in refs
            refs[ref]=path
    term=text['Complete'].split('theorem '+p+'_root : '+p+'Part [] = true :=')[1].split('theorem ')[0]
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
    assert max(work)<=goal
    print(size,'paths,',parts,'batches, peak estimated work',max(work))
def take(code,p,branch):
    h,lists=literal_eval(code.split('def '+p+' : SliEntry := ')[1].splitlines()[0])
    (key,)=tuple(k for k,(v,_) in primary.items() if k.startswith(branch) and h==v)
    required=primary[key][1]
    ids=[]
    for mask in lists:
        (i,)=tuple(i for i,A in required.items() if mask==A)
        ids.append(i)
        del required[i]
    assert ids and sorted(ids)==ids
    return key,h,lists,ids
def partsizes(parts):
    return [k+f'Part{i:02d}' for k,n in parts.items() for i in range(n)]
columns='masks rows visits leaves states scans products'.split()
parts={'M':3,'N':5}
mods=['Rows','Transfer']+['Table'+str(i) for i in range(4)]+['Run'+str(i) for i in range(7)]
text=chain('Thymus53',mods+partsizes(parts)+['Complete'],'Thalictrum53Complete')
r=text['Rows']
assert 'def tmxCases (b : Bool) := if b then tmxLow else tmxHigh' in r
assert 'def tmxKeep (b : Bool) := if b then tmxL23 else tmxH50' in r
assert '∀ A ∈ z.2, teuCheck z.1 A = true →' in r
assert 'stxCheck pnxFermat 6 b z.1 (swxMasks b z.2)' in text['Transfer']
assert 'swx_mask listed dis' in text['Transfer']
assert 'teu_select D large cost ha' in text['Complete']
allcode='\n'.join(text.values())
totals=Counter()
print('Fermat fuel 6. Family group vector',' '.join(columns),'oneBasedMasks')
for tag,letters,b in [('Low','ABCD','true'),('High','EFGHIJKLMN','false')]:
    seq=r.split('def tmx'+tag+' : List SliEntry := [')[1].split(']')[0]
    assert seq.split(',')==['tmx'+k for k in letters]
    for k in letters:
        p='tmx'+k
        key,h,lists,ids=take(r,p,tag[0])
        assert f'theorem tmx_ready_{k} : swxReady {b} {p} := by\n  unfold swxReady stxReady\n  decide +kernel' in allcode
        test=f'theorem tmx_test_{k} : tmxCheck {b} {p} = true :='
        stats,weights=search(h,b=='true',lists,k in parts)
        totals+=stats
        print(k,key,h,*(stats[c] for c in columns),ids)
        if k in parts:
            assert test+f'\n  tmx_root (b := {b}) (z := {p}) {p}_same {p}_root' in text['Complete']
            audit(k,p,parts[k],weights,42000,b)
        else:
            assert test+' by\n  decide +kernel' in allcode and weights['']<=45000
print('Totals',*(totals[c] for c in columns))
assert totals['masks']==83
survivors=[]
for label,expected in [('L23',[27,28,44,75]),('H50',[2])]:
    k,h,lists,ids=take(r,'tmx'+label,label[0])
    assert k==label and ids==expected
    print('Retained',k,h,ids)
    survivors.extend(map(set,lists))
assert not any(masks for h,masks in primary.values())
common=sorted(set.intersection(*survivors))
assert common==[7,37,127,157,271,607,1087]
assert ' ∧ '.join(f'{j} ∈ A' for j in common) in r
print('All 88 passing masks accounted for. Common keys',common)
