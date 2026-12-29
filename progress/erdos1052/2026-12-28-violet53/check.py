"""Independent checks for Violet53.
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
parent='Vinca53Complete'
text={}
claims=[]
for suffix in ('Start', 'Split', 'Factor', 'Complete'):
    module='Violet53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==11
print('Violet53',len(text),'modules,',len(claims),'theorems')
assert "vltReady n S (K \\ L) (X ∪ Z)" in text["Split"]
assert "vltReady n S (W.erase m) (insert m (A \\ vltSpent m))" in text["Complete"]
data = read('verbena53','Verbena53Data.lean','9e3cce363c260e3abbcc97fcd39727ebf7e4c75e92e04235deb753d8b5122cdc')
extra,plain = data.split("if b then ",1)[1].split("def vrb13567",1)[0].split("  else ")
def parse(x):return frozenset(map(int,re.findall(r'\d+',x)))
def split(block):
    return [(parse(z),parse(x)) for z,x in re.findall(r'\((\{[^{}]+\}),\s*(\{[^{}]+\})\)',block)]
states = [split(plain),split(extra)]
mandatory = states[0][-1][1]
assert [len(s) for s in states]==[11,13]
assert states[1][-1][1]==mandatory|{13567}
def prime(q):
    return q>=2 and all(q%d for d in range(2,isqrt(q)+1))
def factor(q):
    m = q+1
    i = 0
    while m%2==0:m//=2;i+=1
    fs = set()
    for d in range(3,isqrt(m)+1,2):
        while m%d==0:fs.add(d);m//=d
    if m>1:fs.add(m)
    assert i>0 and q+1==2**i*prod(fs)
    return frozenset(fs)
def ratio(W):
    return prod((Q(r,r+1) for r in W),start=Q(1))
def valid(W,A):
    odd = [p for r in W for p in factors[r]]
    return len(odd)==len(set(odd)) and set(odd)<=W|A and not W&mandatory
pool = [13,61,73,313,487,541,2503,4327,4621,5503,9241,15583,18481,131071,524287]
assert all(prime(q) and q%6==1 for q in pool)
factors = {r:factor(r) for r in pool}
samples = steps = 0
for rows in states:
    budget,keys = rows[-1]
    for z,x in rows[:-1]:
        for A in (x|z,(keys-x)|(budget-z)):
            assert (x|z)&((keys-x)|(budget-z))==set()
            # Build synthetic residual sets of increasing vertices. At each
            # inclusion the already available pool must pay the odd factors.
            for start in range(len(pool)):
                W = set()
                supply = set(A)
                for r in pool[start:]:
                    if factors[r]<=supply:
                        supply-=factors[r]
                        supply.add(r)
                        W.add(r)
                B = set(A)
                assert W and valid(W,B)
                samples+=1
                while W:
                    m = min(W)
                    rest = W-{m}
                    assert factors[m]<=B and Q(m,m+1)*ratio(rest)==ratio(W)
                    B = (B-factors[m])|{m}
                    assert valid(rest,B)
                    W = rest
                    steps+=1
print("Both sides of 22 proper states checked,",samples,"synthetic residual sets")
print("Verified",steps,"least-vertex transitions and exact ratios")
