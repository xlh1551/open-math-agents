"""Independent rational and modular checks for the index-sixty root argument.
Usage: python3 -B check.py [ROOT]. The default ROOT is the package parent.
The transfers to the actual binary forest are the content of the Lean files.
"""
from ast import literal_eval
from fractions import Fraction as Q
from hashlib import sha256
from math import prod, isqrt
from pathlib import Path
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
parent='Trigonella53Complete'
text={}
claims=[]
for suffix in ('Price','Seven','Complete'):
    module='Tulipa53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==16
print('Tulipa53',len(text),'modules,',len(claims),'theorems')
thymus=read('thymus53','Thymus53Rows.lean','0ec4e7d7afdb41f5c1deaf48def0d078acb6210c55a7aa2e1de7250a59cc47e9')
tilia=read('tilia53','Tilia53Rows.lean','2452d079cdfe56c76987ebfdded8123d4b492d0c40dbe3c1efc379f92e1da514')
tail=read('lotus53','Lotus53Free.lean','9dd64670384b535389d3593462c2870f3f29bce64a0a4d2cafc5800a9309f725')
eye=read('eyebright','EyebrightData.lean','48e321c20072977c8514f17a177597b609ac619873fe0b349ac40c5ea9a33f93')
lilac=read('lilac53','Lilac53Data.lean','4fd3917a1e513139b7f7ac0c4ea3c4807308bcb2c30b6b78f9463a405e86e729')
debit=read('lilac53','Lilac53Rows.lean','da25d730945d47f47da70898b5a0272a6369c10355be6c756c594469c06dc2c0')
clover=read('clover','CloverComplete.lean','0692772a445508486a9e8b87a8e532ffd5254491993b70457303b1c0f34de2f2')
primes=read('trigonella53','Trigonella53Primes.lean','5270a5939a17c2cf9fdcb46efa3abfd77822ab2427fae3f233a46d440035cec6')
h,[A]=literal_eval(thymus.split('def tmxH50 : SliEntry := ')[1].splitlines()[0])
assert h==(1,6,2,3,1) and A==literal_eval(tilia.split('def tlxU : List ℕ := ')[1].splitlines()[0])
assert len(A)==len(set(A))==14 and 43 in A and 13567 not in A
support=(11,17,19,53,79)
M=prod(p**i for p,i in zip(support,h,strict=True))
assert M.bit_length()==60 and 2**7+1==3*43
print('High 50 mask 2',sorted(A),'charges',h)
C=literal_eval(eye.split('  | primary => ')[1].split('\n  | secondary')[0])
C+=literal_eval(lilac.split('eybData .primary ++')[1].split('\n\n')[0].strip())
assert len(C)==len(dict(C))==168
s=10**6
scale={q:max(1000,min(s,w)) for q,w in C}
def y(q):return Q(q*s-scale.get(q,s),s*(q+1))
assert 'def lotLoss : ℚ := 1-1/805306368' in tail
assert 'def lotTail : ℚ := llbY 131071 * (llbY 524287 * lotLoss)' in tail
L=y(131071)*y(524287)*(1-Q(1,805306368))
premiums=dict((int(p),int(v)) for p,v in re.findall(r'if s = (\d+) then (\d+)',debit))
assert premiums=={11:28,17:25,19:25,53:3,79:3}
assert 'llp_complete D shape C' in text['Price'] and 'llp_difference inT' in text['Price']
assert 'if s = 17 then 1 else if s = 53 ∧ b = false then 1 else 0' in text['Seven']
assert 'if b then insert 13567 tlxU.toFinset else tlxU.toFinset' in text['Seven']
assert '(43 : ℚ)/(43+1) * ((∏ p ∈ (tulKeys b).erase 43, llbY p) * lotTail)' in text['Seven']
assert 'fmtRatio tmxH50.1 * (1+1/2^30)' in text['Seven']
def valuation(z,p):
    v=0
    while z%p==0:
        z//=p
        v+=1
    return v
for extra in [False,True]:
    X=A+([13567] if extra else [])
    z=prod(q+1 for q in X)
    left=tuple(i-valuation(z,p) for i,p in zip(h,support,strict=True))
    assert left==(0,1,0,int(not extra),0)
    assert z*prod(p**i for p,i in zip(support,left,strict=True))==M*2**valuation(z,2)
    debitprod=prod(Q(s+premiums[p],s)**i for p,i in zip(support,left,strict=True))
    base=Q(2**61,3*M)
    upper=debitprod*base*(1+Q(1,2**30))
    old=L*prod(y(q) for q in X)
    bound=Q(43,44)*L*prod(y(q) for q in X if q!=43)
    assert old<upper<bound and bound*y(43)==old*Q(43,44)
    assert int((bound/upper-1)*s)==(30 if extra else 101)
    print('13567 selected',extra,'spare vector',left,'debit',debitprod)
    print('Exact price minus upper bound',bound-upper)
    print('Relative excess in millionths rounded down',int((bound/upper-1)*s))
forced=literal_eval(clover.split('def clvForced : Finset ℕ := ')[1].splitlines()[0])
B=forced.union(A,{13567})
assert len(B)==19 and min(B)>=5 and all(all(p%d for d in range(2,isqrt(p)+1)) for p in B)
assert 'insert 2 (insert 3 (clvForced ∪ tlxU.toFinset))' in primes
assert '∀ r ∈ insert 13567 tgnFixed' in text['Complete']
assert '13 ≤ 6*i+1 → 6*i+1 ∣ r-1 → ¬r ∣ 2^(6*i+1)+1' in text['Complete']
assert '∀ q ∈ clvForced ∪ lotChosen n S, ∃! r, r ∈ anchorForest n S ∧ q ∣ r+1' in text['Complete']
tests=[(p,d) for p in sorted(B) for d in range(7,p,6) if (p-1)%d==0]
hits=[(p,d) for p,d in tests if pow(2,d,p)==p-1]
assert hits==[(43,7)]
orders=[(p,next(d for d in range(1,p) if pow(-2,d,p)==1)) for p in sorted(B)]
assert [(p,d) for p,d in orders if d%6==1]==hits
for d,k in [(13,2731),(19,174763)]:
    assert 2**d+1==3*k and all(k%i for i in range(2,isqrt(k)+1))
    assert d%5!=2 and ('show Nat.Prime '+str(k)) in text['Complete']
assert [d for d in range(2,32) if d%6==1 and d not in (7,13,19) and d%5]==[31]
base=text['Complete'].split('theorem tul_divisor13 ')[1].split('theorem tul_divisor ')[0]
strong=text['Complete'].split('theorem tul_divisor ')[1].split('theorem tul_test')[0]
order=text['Complete'].split('theorem tul_not_root ')[1].split('theorem tul_parent ')[0]
assert '13 ≤ d ∧ d % 6 = 1' in base and 'tul_small' not in base
assert '31 ≤ d ∧ d % 6 = 1' in strong and 'tul_divisor13 D seven div ne' in strong
assert 'tul_divisor13 D seven div ne' in order and 'exact test low factor power' in order
assert 'd ≠ 1 → 31 ≤ d ∧ d % 6 = 1' in text['Complete']
print('Prime quotients at 13 and 19 excluded by the shifted index relation')
print('Orders of -2',orders)
print(len(tests),'eligible powers from 7, only hits',hits)
