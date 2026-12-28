"""Audit actual arithmetic inputs and finite case selection for Tanacetum53.
Usage: python3 -B check.py [ROOT]. The default ROOT is the parent directory.
This program does not verify Lean proofs.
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
pkg='Tanacetum53'
first=pkg=='Swertia53'
pre='swx' if first else 'tcx'
def sibling(s,file,digest):
    for parent in dict.fromkeys((root,here.parent)):
        for folder in [parent/s,*sorted(parent.glob('20??-??-??-'+s),reverse=True)]:
            if not (folder/file).is_file():continue
            data=(folder/file).read_bytes()
            assert not digest or sha256(data).hexdigest()==digest
            return data.decode()
    raise FileNotFoundError(file)
def table():
    text=sibling('statice53','Statice53Data.lean','8d8b32f461ea4587f292a945303210a5b1adf1f8ad8b42a4d669fbded7504df7')
    rows=literal_eval(text.split('def stxUniverse : List MyxRow := ')[1].split('\ndef ')[0].strip())
    assert len(rows)==242 and [p for p,c,C in rows]==sorted({p for p,c,C in rows})
    for p,c,C in rows:
        assert 2<p<22000 and (p+1)%(2**(c+1))==2**c and c>0
        assert len(set(C))==len(C) and all(q<p and q not in bases for q in C)
        n=(p+1)//(2**c*prod(C))
        assert n*2**c*prod(C)==p+1
        for q in bases:
            while n%q==0:n//=q
        assert n==1
    return rows
def selection():
    code=(here/(pkg+'Rows.lean')).read_text()
    transfer=(here/'Swertia53Transfer.lean').read_text() if first else sibling('swertia53','Swertia53Transfer.lean',None)
    for s in ('if b then M.map (fun A => 31 :: A) else M',
              'stxReady b (z.1, swxMasks b z.2)','stxCheck paePlain 3 b z.1 (swxMasks b z.2)'):
        assert s in transfer
    assert f'def {pre}Cases (b : Bool) := if b then {pre}Low else {pre}High' in code
    entries={}
    for tag,h,label,idx in re.findall(r'def '+pre+r'([LH]\d+) : SliEntry := \((\([0-9,]+\)),sgo(Low|High)(\d+)\)',code):
        assert tag==label[0]+idx and tag not in entries
        entries[tag]=literal_eval(h)
    assert len(entries)==(7 if first else 17)
    for label in ('Low','High'):
        seq=code.split('def '+pre+label+' : List SliEntry := [')[1].split(']')[0]
        assert seq.split(', ')==[pre+k for k in entries if k.startswith(label[0])]
    allcode=[]
    chain=(['Transfer'] if first else [])+['Rows']+['Table'+str(i) for i in range(2 if first else 4)]
    chain+=['Run'+str(i) for i in range(2 if first else 5)]+['Complete']
    parent='Succisa53Complete' if first else 'Swertia53Complete'
    for suffix in chain:
        m=pkg+suffix
        text=(here/(m+'.lean')).read_text()
        assert text.startswith('import '+parent+'\n')
        assert '#print axioms ' in text
        assert re.findall(r'^theorem (\w+)',text,re.M)==re.findall(r'^#print axioms (\w+)',text,re.M)
        allcode.append(text)
        parent=m
    allcode='\n'.join(allcode)
    for kind,pred in (('ready','swxReady'),('test','swxCheck')):
        goals=re.findall(r'theorem '+pre+'_'+kind+r'_([LH]\d+) : '+pred+r' (true|false) '+pre+r'([LH]\d+)( = true)? := by',allcode)
        assert sorted(goals)==sorted((k,'true' if k.startswith('L') else 'false',k,' = true' if kind=='test' else '') for k in entries)
    return entries
def primary():
    actual={}
    for label,digest in (('Low','ce55f5d3804b0a445195535400992126b9c086ed7c21774ba3f384877d5b635a'),
                         ('High','5162e7398ab2d1164c2dd8c309fd44cd3daea8ec3c0b9b3e5c3ccd06be8a98a1')):
        text=sibling('selago53','Selago53'+label+'.lean',digest)
        rows=re.findall(r'\((\([0-9, ]+\)),(sgo'+label+r'\d+)\)',text)
        assert len(rows)==(53 if label=='Low' else 89)
        for raw,name in rows:
            k=label[0]+name[-2:]
            h=literal_eval(raw)
            assert sum(h)==13 and k not in actual
            rawsets=text.split('def '+name+' : List (List ℕ) := ')[1].split('\n\n')[0]
            actual[k]=h,list(map(frozenset,literal_eval(rawsets)))
    return actual
def m(h):return prod(q**i for q,i in zip(bases,h,strict=True)).bit_length()
def required(actual):
    cut=set()
    endpoints={}
    for tag,(h,masks) in actual.items():
        p,q,r,s,t=h
        low=tag.startswith('L')
        if p>2:continue
        if first:
            if t==0:cut.add(tag)
            continue
        if t==0 or (m(h)==57 and not low):continue
        if q>7 or r>6 or m(h)<59 or (low and (p>1 or m(h)<60)):
            cut.add(tag)
        elif m(h)==59:
            if h in ((1,3,6,2,1),(1,7,2,1,2)):
                assert not low and all({7,31,43,67,157,607}<=A for A in masks)
                endpoints[tag]=h
            else:cut.add(tag)
    if not first:assert set(endpoints)=={'H38','H54'}
    return cut
bases=(11,17,19,53,79)
B,D,L,F100=2**62,2**500,22000,factorial(100)
levels=[(15,43),(14,91),(13,186),(12,377),(11,759),(10,1523),(9,3050),(8,6105)]
assert all((5+k)**16<=2**70 and (70+16*H)*2**k<=16*1564160 for k,H in levels)
def evaluate(h,low,pool,rows):
    bits=m(h)
    assert (22 if low else 16)<=bits<=66
    target=prod(q**i for q,i in zip(bases,h,strict=True))
    a=target*(128 if low else 1)
    d=2**bits*(121 if low else 1)
    slots=bits-(22 if low else 16)
    masks=[A|{31} if low else A for A in pool]
    seen=set()
    graph=[]
    for p,c,C in rows:
        if low and (p+1)%11==0 and p not in (43,373):continue
        if any(p not in A for A in masks) and set(C)<=seen:
            seen.add(p)
            graph.append((p,c,frozenset(C)))
    if low:assert not {31,61}&seen
    cells=[[int(B*Q(L,L+1)**e*Q(2**28,2**28+1)**11) for e in range(51)]]
    for p,c,_ in reversed(graph):
        nxt=cells[-1]
        cells.append([min(w,nxt[e-c]*p//(p+1)) if e>=c else w for e,w in enumerate(nxt)])
    cells.reverse()
    stats=Counter(masks=len(pool),rows=len(graph))
    def advance(j,u,v,F,lo,fuel):
        assert u>v>0 and 0<=j<=61 and lo>=L
        stats['states']+=1
        cuts=[]
        for k,H in levels:
            if u>2**H:continue
            if j<=k:return
            R=2**min(120,(H-(u-1).bit_length())//(j-k))
            if R<lo:continue
            assert u*R**(j-k)<=2**H and j<=R
            c=j-k-1
            y=u*D*(R-k-1)
            z=v*(D+1)*R
            if (lo+1-c)*y>(lo+1)*z:return
            if u*D*(R-j)>z:
                cuts.append((max(lo,v//(u-v)+1),min(R,c*y//(y-z)),c))
        assert cuts
        if any(b>=t or c==0 for b,t,c in cuts):return
        assert fuel>0
        stats['scans']+=1
        b,t,c=cuts[0]
        factors=sorted(set(bases)|F)
        def smooth(x,i,start):
            stats['products']+=1
            if x>b and x%6==2 and (not low or x%11) and gcd(x-1,F100)==1:
                p=x-1
                g=gcd(u*p,v*x)
                advance(j-i,u*p//g,v*x//g,{q for q in F if x%q}|{p},x,fuel-1)
            for w in range(start,len(factors)):
                q=factors[w]
                if x*q>t:break
                smooth(x*q,i,w+int(q not in bases))
        for i in range(1,c+1):
            if 2**i>t:break
            smooth(2**i,i,0)
    def visit(i,e,x,y,F,live):
        stats['visits']+=1
        if y*a>=x*d or x*cells[i][e]*d*D>y*B*a*(D+1):return
        if i==len(graph):
            stats['leaves']+=1
            g=gcd(x*d,y*a)
            advance(e+11,x*d//g,y*a//g,F,L,3)
            return
        visit(i+1,e,x,y,F,live)
        p,c,C=graph[i]
        if c<=e and C<=F:
            viable=[A for A in live if p not in A]
            if viable:visit(i+1,e-c,x*p,y*(p+1),(F-C)|{p},viable)
    visit(0,slots,1,1,set(),masks)
    return stats
rows=table()
actual=primary()
chosen=selection()
assert set(chosen)==required(actual)
keys='masks rows visits leaves states scans products'.split()
print(pkg,'plain fuel 3',' '.join(keys))
total=Counter()
for tag,h in chosen.items():
    original,pool=actual[tag]
    assert original==h
    stats=evaluate(h,tag.startswith('L'),pool,rows)
    print(tag,h,*(stats[k] for k in keys))
    total+=stats
print('groups',len(chosen),'totals',*(total[k] for k in keys))
assert tuple(total[k] for k in ('masks','visits','leaves','states','products'))==(
    (31,25788,590,734,4442) if first else (63,83839,1086,1497,22918))
print('arithmetic complete')
