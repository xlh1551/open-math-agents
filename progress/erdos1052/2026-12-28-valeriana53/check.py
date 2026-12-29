"""Independent checks for Valeriana53.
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
parent='Vaccinium53Complete'
text={}
claims=[]
for suffix in ('Charges', 'Interval', 'Level', 'Complete'):
    module='Valeriana53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==18
print('Valeriana53',len(text),'modules,',len(claims),'theorems')
thymus=read('thymus53','Thymus53Rows.lean','0ec4e7d7afdb41f5c1deaf48def0d078acb6210c55a7aa2e1de7250a59cc47e9')
tilia=read('tilia53','Tilia53Rows.lean','2452d079cdfe56c76987ebfdded8123d4b492d0c40dbe3c1efc379f92e1da514')
tail=read('lotus53','Lotus53Free.lean','9dd64670384b535389d3593462c2870f3f29bce64a0a4d2cafc5800a9309f725')
eye=read('eyebright','EyebrightData.lean','48e321c20072977c8514f17a177597b609ac619873fe0b349ac40c5ea9a33f93')
lilac=read('lilac53','Lilac53Data.lean','4fd3917a1e513139b7f7ac0c4ea3c4807308bcb2c30b6b78f9463a405e86e729')
debit=read('lilac53','Lilac53Rows.lean','da25d730945d47f47da70898b5a0272a6369c10355be6c756c594469c06dc2c0')
h,[A]=literal_eval(thymus.split('def tmxH50 : SliEntry := ')[1].splitlines()[0])
assert h==(1,6,2,3,1) and A==literal_eval(tilia.split('def tlxU : List ℕ := ')[1].splitlines()[0])
A=sorted(A)
assert len(A)==len(set(A))==14
M=prod(p**i for p,i in zip((11,17,19,53,79),h,strict=True))
def odd(q):return q//(q&-q)
assert M.bit_length()==60 and M==17*53*prod(odd(p+1) for p in A)
C=literal_eval(eye.split('  | primary => ')[1].split('\n  | secondary')[0])
C+=literal_eval(lilac.split('eybData .primary ++')[1].split('\n\n')[0].strip())
assert len(C)==len(dict(C))==168
s=10**6
scale={q:max(1000,min(s,w)) for q,w in C}
def y(q):return Q(q*s-scale.get(q,s),s*(q+1))
assert 'def lotLoss : ℚ := 1-1/805306368' in tail
assert 'def lotTail : ℚ := llbY 131071 * (llbY 524287 * lotLoss)' in tail
L=y(131071)*y(524287)*(1-Q(1,805306368))
assert 'if s = 17 then 25' in debit and 'if s = 53 then 3' in debit
rate={17:Q(s+25,s),53:Q(s+3,s)}

lo=Q(999919,s)
hi=Q(1000011,s)
B=Q(2**61,3*M)*(1+Q(1,2**30))
def valuation(n,p):
    i=0
    while n%p==0:
        n//=p
        i+=1
    return i
S=(11,17,19,53,79)
for extra in (False,True):
    T=A+([13567] if extra else [])
    Z=[17] if extra else [17,53]
    coeff=L*prod(y(q) for q in T)/(B*prod(rate[p] for p in Z))
    floor=Q(999848 if extra else 999919,10**6)
    assert floor<coeff<floor+Q(1,10**6)
    assert (1+Q(1,2**31))/L<hi
    assert prod(odd(q+1) for q in T)*prod(Z)==M
    print('Optional 13567',extra,'residual labels',Z,'lower bound',floor)
    print('Exact positive slack',coeff-floor)
    # Check the state and product identities on every subset and
    # residual assignment, including the empty residual assignment.
    count=0
    shifts={q:tuple(valuation(q+1,p) for p in S) for q in T}
    for i in range(len(T)+1):
        for X in combinations(T,i):
            charge=tuple(sum(shifts[q][j] for q in X) for j in range(5))
            product=prod(odd(q+1) for q in X)
            assert product==prod(p**v for p,v in zip(S,charge,strict=True))
            for k in range(1+len(Z)):
                for W in combinations(Z,k):
                    state=tuple(v+int(p in W) for p,v in zip(S,charge,strict=True))
                    assert all(v<=m for v,m in zip(state,h,strict=True))
                    assert prod(p**v for p,v in zip(S,state,strict=True))==product*prod(W)
                    assert sum(state)==sum(charge)+len(W)
                    count+=1
    assert count==65536
    print('Support vectors and products checked',count)
assert 'if b then 999848 else 999919' in text['Interval']
assert 'if b then {17} else {17,53}' in text['Charges']
assert 'valRate (valZ L K) * valRate (valZ L (H \\ K)) ≤ valRate (valBudget b)' in text['Charges']
assert 'arn_strict D seed big small div' in text['Level']
assert 'valNear b (valBase x.1 * ∏ q ∈ x.2, vacCoeff q)' in text['Interval']
assert 't ≠ 1 → valReady b (valState n S t)' in text['Complete']
assert 'valState n S t < valState n S u' in text['Complete']
