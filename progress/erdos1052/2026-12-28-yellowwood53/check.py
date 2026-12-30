"""Independent checks for Yellowwood53.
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
parent='Yarrow53Complete'
text={}
claims=[]
for suffix in ('Period', 'First', 'Second', 'Complete'):
    module='Yellowwood53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==8
print('Yellowwood53',len(text),'modules,',len(claims),'theorems')
from math import gcd
for name,q,d,b,t,F in [('First',623617,21,590643,29,1841153),('Second',10383361,13,3924572,26,1198081)]:
    assert all(str(v) in text[name] for v in (q,d,b,t,F))
    assert (q-1)%3072==0 and (q-1)%24576!=0
    assert pow(17,512*d,q)==b
    assert pow(b,2*t,q)==1
    assert [i for i in range(2*t) if pow(b,i,q)==q-1]==[t]
    assert d%2==1 and pow(17,512*t,F)==F-1
    x=pow(17,512,q)
    r=1
    found=[]
    for k in range(5000):
        if r==q-1:
            found.append(k)
            assert k%(2*t)==t and pow(17,512*k,F)==F-1
        r=r*x%q
    assert found
    print('candidate',q,'reduced period',2*t,'first multiplier',found[0],'forced divisor',F)
assert all(1198081%d for d in range(2,isqrt(1198081)+1))
assert 1198080==2**11*3**2*5*13
assert all(pow(14,1198080//d,1198081)!=1 for d in [2,3,5,13])
assert (1198081+1)%353==0
for v in [1841153,353]:
    assert v%3==2 and gcd(v,2*11*17*19*41*53*79)==1
print('Direct obstruction at 1841153 and second obstruction at 353 verified')
