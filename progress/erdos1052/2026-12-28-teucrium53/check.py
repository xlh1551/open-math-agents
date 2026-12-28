"""Independent finite checks for the supplier criterion.
Uses the actual Teucrium53 test, Lotus53 keys and Selago53 groups.
The logical transfer to forests is checked in Lean.
"""
from ast import literal_eval
from hashlib import sha256
from math import prod
from pathlib import Path
import re,sys
if not __debug__:raise RuntimeError('Enable assertions')
here=Path(__file__).resolve().parent
base=Path(sys.argv[1]) if len(sys.argv)>1 else here.parent
def read(package,file,digest):
    for d in [base/package,*sorted(base.glob('20??-??-??-'+package),reverse=True)]:
        if not (d/file).is_file():continue
        data=(d/file).read_bytes()
        assert sha256(data).hexdigest()==digest
        return data.decode()
    raise FileNotFoundError(file)
sources={}
chain='Tanacetum53Complete\nimport ArnicaComplete'
for tag in ('Keys','Supplier','Mask','Complete'):
    name='Teucrium53'+tag
    text=(here/(name+'.lean')).read_text()
    assert text.startswith('import '+chain+'\n')
    assert '#print axioms ' in text
    assert re.findall(r'^theorem (\w+)',text,re.M)==re.findall(r'^#print axioms (\w+)',text,re.M)
    chain=name
    sources[tag]=text
lot=read('lotus53','Lotus53Keys.lean','d5641d0daeb970362e21c5e4fb3de757d2e5e3aded270de201ca7697be83d627')
keys=literal_eval(lot.split('def lotPaid : List ℕ := ')[1].split('\n\n')[0])
assert 'def lotFree : Finset ℕ := {7,31,127,8191}' in lot
keys+=[7,31,127,8191]
assert len(keys)==len(set(keys))==40
assert '∀ r ∈ lotKeys, r % 8 = 3 →' in sources['Keys']
assert '∀ i ∈ List.range (r / 6 + 1), 13 ≤ 6*i+1 → 6*i+1 ∣ r-1 → ¬r ∣ 2^(6*i+1)+1' in sources['Keys']
assert 'arn_complete D large' in sources['Supplier']
assert 'let x := ∏ q ∈ A.toFinset, (q+1)' in sources['Mask']
assert 'decide (¬11^h.1 ∣ x ∨ ¬17^h.2.1 ∣ x ∨ ¬53^h.2.2.2.1 ∣ x)' in sources['Mask']
print('Lotus keys',len(keys))
for r in keys:
    if r%8!=3:continue
    candidates=[]
    for t in range(13,r+2,6):
        if (r-1)%t:continue
        rem=(pow(2,t,r)+1)%r
        assert rem!=0
        candidates.append((t,rem))
    print('residue 3 mod 8',r,'candidates (index, remainder)',candidates)
done=sources['Complete']
assert 'def teuDrop (b : Bool) := if b then teuLow else teuHigh' in done
assert 'y.1 ∈ teuDrop b ∨ ¬(if b then 1 ≤ y.1.2.1 else y.1.2.2.2.2 ≤ 6)' in done
for label,digest in (('Low','ce55f5d3804b0a445195535400992126b9c086ed7c21774ba3f384877d5b635a'),
                     ('High','5162e7398ab2d1164c2dd8c309fd44cd3daea8ec3c0b9b3e5c3ccd06be8a98a1')):
    text=read('selago53','Selago53'+label+'.lean',digest)
    primary=re.findall(r'\((\([0-9, ]+\)),(sgo'+label+r'\d+)\)',text)
    low=label=='Low'
    assert len(primary)==(53 if low else 89)
    drop=literal_eval(done.split('def teu'+label+' : List ChvVector :=')[1].split('\n\n')[0].strip())
    assert len(drop)==len(set(drop))==(4 if low else 12)
    removed={}
    original=remaining=0
    for h,name in primary:
        h=literal_eval(h)
        pool=literal_eval(text.split('def '+name+' : List (List ℕ) := ')[1].split('\n\n')[0])
        keep=0
        for A in pool:
            assert len(set(A))==len(A) and set(A)<=set(keys)
            x=prod(q+1 for q in A)
            keep+=bool(x%11**h[0] or x%17**h[1] or x%53**h[3])
        original+=len(pool)
        remaining+=keep
        if h in drop or (h[1]==0 if low else h[4]>6):assert keep==0
        if h in drop:removed[h]=name
    assert set(removed)==set(drop)
    print(label,'all groups',len(primary),'masks',original,'passing the supplier test',remaining)
    print('Excluded vectors',len(removed),*[removed[h] for h in drop])
print('Finite supplier checks complete')
