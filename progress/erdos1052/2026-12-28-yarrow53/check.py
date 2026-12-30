"""Independent checks for Yarrow53.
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
parent='Xylosma53Complete'
text={}
claims=[]
for suffix in ('Eleven', 'Level', 'Root', 'Parent', 'Complete'):
    module='Yarrow53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==9
print('Yarrow53',len(text),'modules,',len(claims),'theorems')
from math import gcd
def prime(q):
    return q>1 and all(q%d for d in range(2,isqrt(q)+1))
q=1691123713
assert prime(q) and prime(17203) and q-1==2**15*3*17203
assert pow(7,q-1,q)==1 and all(pow(7,(q-1)//d,q)!=1 for d in (2,3,17203))
assert pow(11,2048,q)==q-1
assert all((pow(11,2048*u,q)+1)%q==0 for u in range(1,1000,2))
assert (q+1)%23==0 and 23%3==2 and gcd(23,2*11*17*19*41*53*79)==1
assert '4096 ∣ n.factorization 11' in text['Eleven']
assert '3 * 2^(yrrLevel s+1) ∣ q-1' in text['Root']
print('Trial division and predecessor certificate checked for',q)
print('Odd multiples through 999 of the exponent 2048 all give the obstructed shift')
levels={11:12,17:9,19:13,53:18,79:12}
for s,j in levels.items():
    step=3*2**(j+1)
    assert step%3072==0 and (s==17 or step%24576==0)
    print('base',s,'exponent multiple',2**j,'step',step)
count=0
for q in range(3,10000,2):
    if not prime(q):continue
    for s in levels:
        for j in range(8):
            for u in (1,3,5,7,9):
                if pow(s,(2**j)*u,q)!=q-1:continue
                count+=1
                assert (q-1)%2**(j+1)==0
                if q%6==1:assert (q-1)%(3*2**(j+1))==0
print('Small order examples checked',count)
