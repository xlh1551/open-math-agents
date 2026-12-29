"""Independent checks for Viscaria53.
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
parent='Violet53Complete'
text={}
claims=[]
for suffix in ('Interval', 'Shift', 'Table', 'Attach', 'Complete'):
    module='Viscaria53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==11
print('Viscaria53',len(text),'modules,',len(claims),'theorems')
assert 'def vsaDelta : ℚ := 1 + 1/2^55' in text['Interval']
assert 'def vsaJ (x : ValState) : ℕ := Nat.log2 (vsaMass x)' in text['Shift']
assert '1/vsaDelta ≤ vsaP r * arnRatio W ∧ vsaP r * arnRatio W ≤ vsaDelta' in text['Attach']
data = read('verbena53','Verbena53Data.lean','9e3cce363c260e3abbcc97fcd39727ebf7e4c75e92e04235deb753d8b5122cdc')
extra,plain = data.split("if b then ",1)[1].split("def vrb13567",1)[0].split("  else ")
def parse(x):return frozenset(map(int,re.findall(r'\d+',x)))
def split(block):
    return [(parse(z),parse(x)) for z,x in re.findall(r'\((\{[^{}]+\}),\s*(\{[^{}]+\})\)',block)]
states = [split(plain),split(extra)]
rows = literal_eval(text['Table'].split('def vsaRows : List VsaRow := ')[1].split('\n\n')[0])
assert [len(s) for s in states]==[11,13] and len(rows)==17
assert all(len(L)==len(set(L)) and a>0 and b>0 for L,a,b in rows)
full = 11*17**6*19**2*53**3*79
delta = 1+Q(1,2**55)
target = Q(2**61,3*full)
assert Q(2,3)<target<target*delta<1
assert 1+Q(1,2**163)<delta
def odd(n):
    while n%2==0:n//=2
    return n
def mass(z,x):return prod(z)*prod(odd(q+1) for q in x)
def ratio(x):return prod(Q(q,q+1) for q in x)
hits = set()
for b,block in enumerate(states):
    budget,keys = block[-1]
    assert mass(budget,keys)==full
    for i,(z,x) in enumerate(block[:-1],1):
        k = 3*mass(z,x)
        assert k*mass(budget-z,keys-x)==3*full
        j, = [a for a in range(62) if 2**a<=k and k*Q(2,3)<delta*2**a]
        assert j==k.bit_length()-1 and delta*2**(j-1)<k*Q(2,3)
        center = Q(2**j,k)
        indices = []
        for side,Z,X,c in [('L',z,x,center),('R',budget-z,keys-x,target/center)]:
            for idx,(pool,num,den) in enumerate(rows,1):
                if set(pool)==Z|X and Q(num,den)*c==ratio(X):
                    indices.append((side,idx))
        (side,idx), = indices
        hits.add(idx)
        print("extra",b,"state",i,"shift",j,"side",side,"normalized row",idx)
assert len(hits)==17
print("22 proper states individually covered and 17 distinct normalized rows attained")
