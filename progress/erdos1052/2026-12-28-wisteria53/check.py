"""Independent checks for Wisteria53.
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
parent='Watercress53Complete'
text={}
claims=[]
for suffix in ('Row06', 'Row08', 'Row01', 'Row09', 'Row12', 'Row15', 'Row10', 'Row05', 'Row16', 'Row03', 'Row04', 'Row07', 'Row13', 'Row17', 'Row14', 'Row02', 'Complete'):
    module='Wisteria53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==20
print('Wisteria53',len(text),'modules,',len(claims),'theorems')
from functools import cache
table=read('viscaria53','Viscaria53Table.lean','3263f1aa6890db469e38c983b59109ec07b6707c3f2c47ad21c613f428b4caf7')
example=read('watercress53','Watercress53Complete.lean','1e511b8ba4461050f0f281365f95eecb33bb7b3d72a167d11e36b9d9fd1d3ff6')
rows=literal_eval(table.split('def vsaRows : List VsaRow := ')[1].split('\n\n')[0])
assert len(rows)==17
for i,r in enumerate(rows,1):
    if i==11:
        assert 'wcr_example.1' in text['Complete']
        assert f'wcrTest {r} = true'.replace(' ','') in example.replace(' ','')
    else:
        assert f'theorem wst_r{i:02} : wcrTest {r} = true := by\n  decide +kernel' in text[f'Row{i:02}']
        assert f'· exact wst_r{i:02}' in text['Complete']
assert 'vsa_prime D large cost at60 (wst_exclude D)' in text['Complete']
keys={7,31,37,43,67,127,157,211,271,607,1087,2311,3391,8191}
s=2**55
delta=Q(s+1,s)
sieve_limit=3_000_000
sieve=bytearray(b"\1")*(sieve_limit+1)
sieve[:2]=bytes(2)
for p in range(2,isqrt(sieve_limit)+1):
    if sieve[p]:
        sieve[p*p::p]=bytes((sieve_limit-p*p)//p+1)
primes=[i for i,flag in enumerate(sieve) if flag]
@cache
def prime(q):
    assert q>=2 and isqrt(q)<=sieve_limit
    if q<=sieve_limit:return bool(sieve[q])
    for p in primes:
        if p*p>q:return True
        if q%p==0:return False
    raise AssertionError(q)
seen=set()
def explore(pool,num,den):
    stack=[(frozenset(pool),0,Q(num,den),0)]
    visits=branches=depth=bound=cases=0
    while stack:
        available,prev,P,d=stack.pop()
        visits+=1
        depth=max(depth,d)
        assert P>delta and d<28
        hi=1+2*(len(available)+2)*P//(P-delta)
        assert 2**49>hi+1
        bound=max(bound,hi)
        if prev>hi or P*hi/(hi+1)<1/delta:continue
        # Flat enumeration of all subset products. Check lower bound with
        # the updated rational product instead of a ceiling formula.
        pool=sorted(available)
        products=[1]
        for p in pool:products+=[v*p for v in products]
        found=set()
        for exp in range(1,(hi+1).bit_length()+1):
            for j,v in enumerate(products):
                q=(v<<exp)-1
                if q<prev or q>hi or q%6!=1 or q in keys:continue
                if q<2:continue
                r=P*Q(q,q+1)
                if r<1/delta:continue
                assert q not in found
                found.add(q)
                seen.add(q)
                cases+=1
                # Trial division, compared with the base-five filter.
                assert prime(q)==(pow(5,q-1,q)==1)
                if prime(q):
                    spent={p for i,p in enumerate(pool) if (j>>i)&1}
                    assert 2**exp*prod(spent)==q+1
                    stack.append(((available-spent)|{q},q+1,r,d+1))
                    branches+=1
    assert visits==branches+1
    return visits,cases,depth,bound
stats=[]
print("row prefixes candidates depth largest-endpoint")
for i,r in enumerate(rows,1):
    result=explore(*r)
    print(i,*result)
    stats.append(result)
columns=list(zip(*stats))
counts=(sum(columns[0]),sum(columns[1]),max(columns[2]),max(columns[3]))
assert counts==(6220,37528,26,8049853920750)
print("total",*counts)
distinct=len(seen)
composite=sum(not prime(q) for q in seen)
assert (distinct,composite)==(1485,1249)
print("Distinct candidates",distinct,"primes",distinct-composite,"composites",composite)
print("All 17 rows close by exact trial division. Base five agrees on every candidate.")
