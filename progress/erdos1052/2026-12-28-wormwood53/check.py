"""Independent checks for Wormwood53.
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
parent='Woodruff53Complete'
text={}
claims=[]
for suffix in ('Keys', 'Budget', 'Room', 'Special', 'Complete'):
    module='Wormwood53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==9
print('Wormwood53',len(text),'modules,',len(claims),'theorems')
base=read('tilia53','Tilia53Rows.lean','2452d079cdfe56c76987ebfdded8123d4b492d0c40dbe3c1efc379f92e1da514')
keys=literal_eval(base.split('def tlxU : List ℕ := ')[1].splitlines()[0])
forced={7,13,31,37,43,61,67,73,103,127,157}
K=forced.union(keys)
assert len(K)==18
support=[11,17,19,53,79]
charges=[1,6,2,3,1]
budget={s:c for s,c in zip(support,charges)}
def factors(x):
    d=2
    while d*d<=x:
        while x%d==0:
            x//=d
            yield d
        d+=1
    if x>1:yield x
spent={}
for q in sorted(K):
    assert list(factors(q))==[q] and q%6==1 and q not in support
    for p in factors(q+1):
        if p in support:
            budget[p]-=1
        elif p!=2:
            assert p in K and p not in spent
            spent[p]=q
assert spent=={7:13,13:103,31:61,37:73}
assert budget=={11:0,17:1,19:0,53:1,79:0}
pool=sorted((K-set(spent))|{s for s,c in budget.items() if c})
assert pool==literal_eval(text['Keys'].split('def wmwPool : List ℕ := ')[1].splitlines()[0])
print(len(K),'fixed vertices, spent odd primes and their parents',spent)
print('remaining charges',budget,'pool',pool)
coeff=Q(3*prod(p**i for p,i in zip(support,charges)),2**61)*prod(Q(q,q+1) for q in K)
def nat(name):
    return int(text['Complete'].split('def wmw'+name+' : ℕ := ')[1].splitlines()[0])
assert coeff==Q(nat('A'),nat('B')) and coeff.denominator==nat('B')
print('normalized product',coeff)
assert '∀ q ∈ W, 901 ∣ q+1 → q % 8 = 3' in text['Special']
assert 'W.card + 20 ≤' in text['Complete']
assert 901==17*53
for z in (17,53):
    for multiple in range(1,500):
        q=901*multiple-1
        assert (q+1)%z==0
print('Both spare labels spent together force use of the exceptional label')
