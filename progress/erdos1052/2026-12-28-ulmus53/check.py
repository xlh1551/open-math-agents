"""Independent checks for Ulmus53.
Usage: python3 -B check.py [ROOT]. The default ROOT is the package parent.
The transfers to the actual binary forest are the content of the Lean files.
"""
from ast import literal_eval
from fractions import Fraction as Q
from hashlib import sha256
from math import prod, isqrt
from pathlib import Path
from itertools import combinations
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
parent='Tussilago53Complete'
text={}
claims=[]
for suffix in ('Residual', 'Allocation', 'Complete'):
    module='Ulmus53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==10
print('Ulmus53',len(text),'modules,',len(claims),'theorems')
thymus=read('thymus53','Thymus53Rows.lean','0ec4e7d7afdb41f5c1deaf48def0d078acb6210c55a7aa2e1de7250a59cc47e9')
tilia=read('tilia53','Tilia53Rows.lean','2452d079cdfe56c76987ebfdded8123d4b492d0c40dbe3c1efc379f92e1da514')
h,[A]=literal_eval(thymus.split('def tmxH50 : SliEntry := ')[1].splitlines()[0])
assert h==(1,6,2,3,1) and A==literal_eval(tilia.split('def tlxU : List ℕ := ')[1].splitlines()[0])
assert len(A)==len(set(A))==14 and 13567 not in A
support=(11,17,19,53,79)
print('Mandatory keys',sorted(A),'support',support,'charges',h)
from itertools import product
def valuation(n,p):
    k=0
    while n%p==0:
        n//=p
        k+=1
    return k
def delta(p):return tuple(int(p==q) for q in support)
for optional in [False,True]:
    keys=A+([13567] if optional else [])
    z=prod(q+1 for q in keys)
    spent=tuple(valuation(z,p) for p in support)
    cap=tuple(h[i]-spent[i] for i in range(len(h)))
    assert cap==(0,1,0,int(not optional),0)
    assert z==2**valuation(z,2)*prod(p**i for p,i in zip(support,spent,strict=True))
    # For each label, permit arbitrary nonnegative charges on the first
    # forest, second forest and remainder, including unused capacity.
    def parts(c):
        return [(x,y,r) for x,y,r in product(range(c+1),repeat=3) if x+y+r<=c]
    total=0
    survivors=[]
    for rows in product(*(parts(c) for c in cap)):
        total+=1
        x,y,r=map(tuple,zip(*rows,strict=True))
        if sum(x)==0 or sum(y)==0:continue
        assert not any(r)
        survivors.append((x,y))
        for i,(a,b,d) in enumerate(rows):
            assert a+b+d==cap[i] and b+d==y[i] and a+d==x[i]
    assert total==(4 if optional else 16)
    assert sorted(survivors)==([] if optional else sorted([(delta(17),delta(53)),(delta(53),delta(17))]))
    print('Optional 13567',optional,'spent',spent,'available',cap)
    print('Allowed triples',total,'both forests positive',len(survivors))
    for x,y in sorted(survivors):print('First',x,'second',y)
assert 'charge (X \\ L) s' in text['Residual']
assert 'ulmRest L (H \\ X) s + ulmRest L X s = ulmRest L H s' in text['Residual']
assert 'tul_spent b' in text['Residual'] and 'tus_spare D tp td big' in text['Residual']
assert 'ulmOne L X z ∧ ulmOne L (H \\ X) y' in text['Allocation']
assert 'tus_prime_disjoint D tp up td ud ne' in text['Complete']
assert 'lotChosen n S = A ∧' in text['Complete']
for p,q in [(17,53),(53,17)]:
    assert f'ulmSplit H A K {p} {q} ∧ ulmSplit H A W {q} {p}' in text['Complete']
