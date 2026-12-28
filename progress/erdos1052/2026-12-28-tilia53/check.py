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
parts={'R':7,'S':7}
text=chain('Tilia53',['Rows','Table']+partsizes(parts)+['Complete'],'Thymus53Complete')
parent=read('thymus53','Thymus53Rows.lean','0ec4e7d7afdb41f5c1deaf48def0d078acb6210c55a7aa2e1de7250a59cc47e9')
bridge=read('thymus53','Thymus53Transfer.lean','e8b983e9e56ad415eab8e0763d8be16d84135458c7b094bf214cf7997fe8df3e')
assert 'stxCheck pnxFermat 6 b z.1 (swxMasks b z.2)' in bridge
assert 'if b then tmxL23 else tmxH50' in parent
lotus=read('lotus53','Lotus53Keys.lean','d5641d0daeb970362e21c5e4fb3de757d2e5e3aded270de201ca7697be83d627')
lavender=read('lavender53','Lavender53Eleven.lean','65de94f2b6f30417f9b569ab8cc6b9f325ab1c25f47b19733f8c414a38c803ea')
keys=set(literal_eval(lotus.split('def lotPaid : List ℕ := ')[1].split('\n\n')[0]))
keys.update(literal_eval(lotus.split('def lotFree : Finset ℕ := ')[1].splitlines()[0]))
skip=literal_eval(lavender.split('def lvdSkip (b : Bool) : Finset ℕ :=\n  if b then ')[1].split(' else')[0])
assert len(keys)==40 and len(keys-skip)==32
for label,expect in [('L23',[27,28,44,75]),('H50',[2])]:
    key,h,masks,ids=take(parent,'tmx'+label,label[0])
    assert key==label and ids==expect
    primary[key]=h,dict(zip(ids,masks,strict=True))
primary={k:primary[k] for k in ('L23','H50')}
r=text['Rows']
assert 'if b then [tlxR,tlxS] else []' in r
assert 'if b then tlxT else tlxU' in r
assert 'if b then tlxT.toFinset else insert 13567 tlxU.toFinset' in r
assert 'teuCheck (tmxKeep b).1 (p :: tlxMask b) = true' in r
assert 'tmx_select D large cost at60 ha' in text['Complete']
assert 'lot_avail (lvd_skip D large ha hb)' in text['Complete']
assert 'teu_mask D large shape added' in text['Complete']
totals=Counter()
print('Fermat fuel 6. Family group vector',' '.join(columns),'oneBasedMasks')
for k in parts:
    p='tlx'+k
    key,h,lists,ids=take(r,p,'L')
    assert key=='L23' and ids==([27] if k=='R' else [28,44])
    assert f'theorem tlx_ready_{k} : swxReady true {p} := by\n  unfold swxReady stxReady\n  decide +kernel' in text['Table']
    test=f'theorem tlx_test_{k} : tmxCheck true {p} = true :='
    assert test+f'\n  tmx_root (b := true) (z := {p}) {p}_same {p}_root' in text['Complete']
    stats,weights=search(h,True,lists,True)
    totals+=stats
    print(k,key,h,*(stats[c] for c in columns),ids)
    audit(k,p,parts[k],weights,54000,'true')
print('Totals',*(totals[c] for c in columns))
assert tuple(totals[c] for c in columns)==(3,74,19084,2210,7334,2066,467865)
survivors=[]
for k,label,idx in [('T','L23',75),('U','H50',2)]:
    h,pool=primary[label]
    assert list(pool)==[idx]
    mask=literal_eval(r.split('def tlx'+k+' : List ℕ := ')[1].splitlines()[0])
    assert mask==pool[idx]
    base=set(mask)
    survivors.append(base)
    allowed=keys-skip if k=='T' else keys
    assert base<=allowed
    M=prod(p**e for p,e in zip(S,h,strict=True))
    x=prod(p+1 for p in base)
    spare=M//gcd(M,x)
    assert spare==(17 if k=='T' else 17*53)
    optional=[]
    for q in sorted(allowed-base):
        y=x*(q+1)
        if all(y%p**(e+1) for p,e in zip(S,h,strict=True)) and any(
             y%p**e for p,e in zip(S,h,strict=True) if p%3==2):
            optional.append(q)
    assert optional==([] if k=='T' else [13567])
    print('Retained',label,idx,'mask',sorted(base),'remaining support product',spare,'possible extra keys',optional)
common=sorted(set.intersection(*survivors))
assert common==[7,37,127,157,211,271,607,1087,2311,8191]
assert '{'+','.join(map(str,common))+'} ⊆ (tlxMask b).toFinset' in r
print('Common keys',common)
