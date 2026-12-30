"""Independent checks for Xylosma53.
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
parent='Xanthium53Complete'
text={}
claims=[]
for suffix in ('Balance', 'Parity', 'Mono', 'Cut', 'Block00', 'Block01', 'Block02', 'Block03', 'Block04', 'Block05', 'Block06', 'Test', 'Complete'):
    module='Xylosma53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==23
print('Xylosma53',len(text),'modules,',len(claims),'theorems')
from collections import Counter
from functools import cache
assert "xntTest 22 = true := xyl_block06" in text["Test"]
assert '82 ≤ n.primeFactors.card' in text['Complete']
keys={7,31,37,43,67,127,157,211,271,607,1087,2311,3391,8191}
fixed=keys|{13,61,73,103}
start=(fixed-{7,13,31,37})|{17,53}
M=11*17**6*19**2*53**3*79
initial=Q(3*M,2**61)*prod(Q(q,q+1) for q in fixed)
s=2**55
delta=Q(s+1,s)
assert M%3==1 and all(q%3==1 for q in fixed)
for e in range(163,3000,6):
    assert ((2**e+1)//3)%3==1 and pow(2,e+1-60,3)==1
for k in range(60):
    assert (pow(2,k,3)==1)==(k%2==0)
assert min(k for k in range(60) if k>22 and k%2==0)+len(fixed)+2+33+5==82
print('Parity and count arithmetic agree')
@cache
def prime(q):
    return q>=2 and all(q%d for d in range(2,isqrt(q)+1))
assert 'decide ((k+1,start,a,b,pool) ∈ cuts)' in text['Cut']
blocks=[]
paths={}
for i in range(7):
    module=text[f'Block{i:02}']
    x=literal_eval(module.split(' : XylState := ')[1].splitlines()[0])
    if i<2:assert f'xylFull xylState{i:02} = true := by decide +kernel' in module
    else:
        prior=[0,1] if i==2 else [i-1]
        assert 'xylPart ['+','.join(f'xylState{j:02}' for j in prior)+']' in module
        assert all(f'exact xyl_block{j:02}' in module for j in prior)
    blocks.append(x)
assert len(set(x[0:2] for x in blocks))==len(blocks)
stats=Counter()
branches=Counter()
stack=[(start,initial,())]
depth=bound=0
seen=set()
while stack:
    available,P,path=stack.pop()
    d=len(path)
    k=22-d
    stats['prefixes']+=1
    previous=path[-1]+1 if path else 0
    for i,x in enumerate(blocks):
        if x[:2]!=(k,previous):continue
        if initial.numerator*prod(path)!=x[2]:continue
        assert initial.denominator*prod(q+1 for q in path)==x[3]
        assert Q(x[2],x[3])==P
        order=sorted(start)
        for q in path:
            order=[q]+[r for r in reversed(order) if (q+1)%r]
        assert order==x[4] and set(order)==available
        assert i not in paths
        paths[i]=path
    depth=max(depth,d)
    assert P>delta and k>=0
    if k==0:continue
    hi=1+k*P//(P-delta)
    assert 2**49>hi+1
    bound=max(bound,hi)
    prev=path[-1]+1 if path else 0
    if prev>hi or P*hi/(hi+1)<1/delta:continue
    # Build a flat list of subset products. Each product occurs once
    # since the available entries are distinct primes in this test.
    products=[1]
    for p in available:
        products.extend([v*p for v in products if 2*v*p<=hi+1])
    assert len(products)==len(set(products))
    for v in products:
        for exp in range(1,((hi+1)//v).bit_length()):
            q=(v<<exp)-1
            if q<prev or q%6!=1 or q in keys:continue
            r=P*Q(q,q+1)
            if r<1/delta:continue
            stats['candidates']+=1
            if (q+1)%901==0 and q%8!=3:
                stats['payment filter']+=1
                continue
            stats['remaining candidates']+=1
            seen.add(q)
            assert prime(q)==(pow(5,q-1,q)==1)
            if prime(q):
                spent={p for p in available if v%p==0}
                assert 2**exp*prod(spent)==q+1
                stack.append(((available-spent)|{q},r,path+(q,)))
                stats['branches']+=1
                branches[(path+(q,))[:1]]+=1
assert stats['prefixes']==stats['branches']+1==2198
assert stats['remaining candidates']==9872 and depth==21 and bound==54119323189
print('Depth',depth,'largest upper endpoint',bound)
for name in sorted(stats):print(name,stats[name])
print('Visits below each first vertex',sorted((k[0],v) for k,v in branches.items()))
print('Distinct candidates after payment test',len(seen),'primes',sum(map(prime,seen)))
print('Base five agrees with exact trial division on every candidate passing the payment test.')

assert len(paths)==7 and paths[6]==()
for i in range(6):
    parent=2 if i in (0,1) else i+1
    assert paths[parent]==paths[i][:len(paths[parent])]
assert paths[0][:-1]==paths[1][:-1]==paths[2]
print('All seven block states match, including the pool order.')
