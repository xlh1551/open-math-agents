"""Independent checks for Xanthium53.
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
parent='Wormwood53Complete'
text={}
claims=[]
for suffix in ('Bound', 'Range', 'Search', 'Complete'):
    module='Xanthium53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==8
print('Xanthium53',len(text),'modules,',len(claims),'theorems')
from random import Random
rng=Random(420053)
assert 'k*a*s / (a*s-(s+1)*b) + 1' in text['Range']
assert 'decide (901 ∣ q+1 ∧ q%8 ≠ 3)' in text['Search']
assert 'xntTest 6 = true' in text['Complete']
s=2**55
delta=Q(s+1,s)
for _ in range(10000):
    k=rng.randrange(1,61)
    W=sorted(rng.sample(range(2,10**6),rng.randrange(1,k+1)))
    P=prod(Q(q+1,q) for q in W)
    a,b=P.numerator,P.denominator
    assert (s+1)*b<a*s
    lo=(s*b-1)//(a*(s+1)-s*b)+1
    hi=k*a*s//(a*s-(s+1)*b)+1
    assert lo<=W[0]<=hi
    assert hi==1+int(k*P/(P-delta))
    assert 1-1/P<=Q(k,W[0]-1)
print('10000 random product bounds and integer intervals checked')
keys=[7,31,37,43,67,127,157,211,271,607,1087,2311,3391,8191]
fixed=keys+[13,61,73,103]
P=Q(3*11*17**6*19**2*53**3*79,2**61)*prod(Q(q,q+1) for q in fixed)
pool=(set(fixed)-{7,13,31,37})|{17,53}
counts=[0,0]
def visit(k,start,P,A):
    assert P>delta
    counts[0]+=1
    if not k:return
    lo=max(start,int(1/(P*delta-1)))
    hi=1+int(k*P/(P-delta))
    for q in range(lo,hi+1):
        if q%6!=1 or q in keys:continue
        if q*P*delta<q+1 or pow(5,q-1,q)!=1:continue
        if (q+1)%901==0 and q%8!=3:continue
        t=q+1
        while t%2==0:t//=2
        B=set(A)
        for p in A:
            if t%p==0:
                t//=p
                B.remove(p)
        if t!=1:continue
        counts[1]+=1
        visit(k-1,q+1,P*Q(q,q+1),B|{q})
visit(6,0,P,pool)
assert counts[0]==counts[1]+1
print('Six-vertex test by scanning consecutive integers, prefixes',counts[0],'accepted candidates',counts[1])
