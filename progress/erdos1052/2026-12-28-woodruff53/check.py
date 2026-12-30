"""Independent checks for Woodruff53.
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
parent='Wisteria53Complete'
text={}
claims=[]
for suffix in ('Roots', 'Payment', 'Unique', 'Other', 'Complete'):
    module='Woodruff53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==8
print('Woodruff53',len(text),'modules,',len(claims),'theorems')
from itertools import product
base=read('tilia53','Tilia53Rows.lean','2452d079cdfe56c76987ebfdded8123d4b492d0c40dbe3c1efc379f92e1da514')
keys=literal_eval(base.split('def tlxU : List ℕ := ')[1].splitlines()[0])
assert len(keys)==len(set(keys))==14
support=[11,17,19,53,79]
charges=[1,6,2,3,1]
assert '(p % 8 = 1 ∨ p % 8 = 3)' in text['Roots']
assert '∀ u ∈ Q.primeFactors, u ≠ r → u % 8 = 1' in text['Unique']
assert '2^104 ≡ 1 [MOD z]' in text['Other']
assert 'p ≠ r → p % 24 = 1' in text['Complete']
def order(a,p):
    x=1
    for k in range(1,p):
        x=x*a%p
        if x==1:return k
    raise AssertionError((a,p))
def valuation(n,p):
    i=0
    while n%p==0:
        i+=1
        n//=p
    return i
for extra in [False,True]:
    A=keys+([13567] if extra else [])
    paid=[sum(valuation(q+1,s) for q in A) for s in support]
    left=[cap-have for cap,have in zip(charges,paid)]
    assert left==[0,1,0,int(not extra),0]
    print('13567 selected',extra,'remaining charges',left)
    labels=[z for z,c in zip(support,left) if c]
    for width in range(1,9):
        # 0 denotes an ordinary root 1 modulo 8. Every other root has
        # one designated payment and residue 3 modulo 8.
        for payments in product([0]+labels,repeat=width):
            if any(payments.count(z)>1 for z in labels):continue
            residues=[3 if p else 1 for p in payments]
            if prod(residues)%8==3:assert residues.count(3)==1
print('All payment patterns up to eight roots checked')
for z in [17,53]:
    period=order(2,z)
    assert 104%period==0 and all(pow(2,e,z)!=z-4 for e in range(1,104,2))
    print('label',z,'order of two',period,'all odd exponents avoid minus four')
    for e in range(1,104,2):
        Q=(2**e+1)//3
        assert (Q+1)%z!=0
        for r in range(z-1,z*10,z):
            assert Q%z!=r%z
assert [p for p in range(24) if p%6==1 and p%8==1]==[1]
print('Residue 1 modulo 6 and modulo 8 forces residue 1 modulo 24')
