"""Independent checks for Yew53.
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
parent='Yellowwood53Complete'
text={}
claims=[]
for suffix in ('Factor', 'Path', 'Block00', 'Block01', 'Block02', 'Block03', 'Block04', 'Block05', 'Block06', 'Block07', 'Complete'):
    module='Yew53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==25
print('Yew53',len(text),'modules,',len(claims),'theorems')
from collections import Counter
from functools import cache
from math import gcd
support={2,11,17,19,53,79}
base={151,241,373,577,631,967,1153,1291,1801,1933}
tiny=support|base|{2887}
A=prod(tiny)
assert A==prod(map(int,re.search(r'def ywxA : ℕ := ([0-9*]+)',text['Factor']).group(1).split('*')))
assert 'Nat.Coprime d ywxA' in text['Path']
assert '3072*i+1' in text['Path'] and 'd < 3000*3000' in text['Path']
assert '2^24 < q' in text['Complete'] and 'yyw_complete' in text['Complete']

# Sieve primes through 4096 once. Independently decide compatibility
# by requiring every factor of each shift to have a valid descent.
def sieve(B):
    ok=[False,False]+[True]*(B-1)
    for p in range(2,isqrt(B)+1):
        if ok[p]:
            for m in range(p*p,B+1,p):ok[m]=False
    return [p for p,v in enumerate(ok) if v]
primes=sieve(4096)
@cache
def factors(x):
    assert 1<x<=2**24+1
    out=[]
    for p in primes:
        if p*p>x:break
        while x%p==0:
            x//=p
            out.append(p)
    if x>1:out.append(x)
    return tuple(out)
@cache
def compatible(q):
    if q in support:return True
    if q%6!=1 or (q<3000 and q not in tiny):return False
    return factors(q)==(q,) and all(map(compatible,factors(q+1)))
assert all(compatible(q) for q in tiny)
survivors=[]
exempt=[]
counts=Counter()
depths=Counter()
children=set()
i=1
for k in range(8):
    src=text[f'Block{k:02}']
    field=src.split('List (List ℕ) :=',1)[1].split('theorem',1)[0]
    rows=literal_eval(field.strip())
    assert len(rows)==(683 if k<7 else 680)
    assert f'ywxRun {i} ywxRows{k:02} = true := by decide +kernel' in src
    assert f'(lo : {i} ≤ j) (hi : j < {i+len(rows)})' in src
    assert f'ywx_block{k:02} j' in text['Complete']
    for row in rows:
        q=3072*i+1
        i+=1
        assert q<=2**24
        if compatible(q):survivors.append(q)
        if not row:
            exempt.append(q)
            continue
        if q%row[0]==0:
            assert len(row)==1 and 1<row[0]<q and factors(q)!=(q,)
            counts['composite']+=1
            continue
        assert factors(q)==(q,)
        depths[len(row)]+=1
        for j,d in enumerate(row):
            assert 2<=d<3000**2 and gcd(d,A)==1 and (q+1)%d==0
            assert factors(d)==(d,)
            if j+1<len(row):
                assert d>=3000 and d%6==1
                children.add(d)
            else:
                assert d<3000 or d%6!=1
                counts['small' if d<3000 else 'residue']+=1
            q=d
assert i==5462 and 3072*i+1>2**24
assert exempt==survivors==[623617,10383361]
assert counts['composite']==4400 and sum(depths.values())==1059
assert len(children)==220 and max(depths)==5
print('Checked',i-1,'progression values in eight blocks.')
print('Reasons for rejection',sorted(counts.items()))
print('Lengths of forbidden paths',sorted(depths.items()))
print('Distinct intermediate primes',len(children),'range',min(children),max(children))
print('Compatible with the descent test',survivors)
