"""Independent finite audit of the low endpoint, supplier price and strict gap.
Usage: python3 -B check.py [ROOT]. The default ROOT is the package parent.
The derivation of the forest inequality from the hypotheses is checked in Lean.
"""
from ast import literal_eval
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd,prod,isqrt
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
parent='Tilia53Complete'
text={}
claims=[]
for suffix in ('Supplier','Budget','Price','Forest','Complete'):
    module='Torilis53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==20
print('Torilis53',len(text),'modules,',len(claims),'theorems')
thymus=read('thymus53','Thymus53Rows.lean','0ec4e7d7afdb41f5c1deaf48def0d078acb6210c55a7aa2e1de7250a59cc47e9')
tilia=read('tilia53','Tilia53Rows.lean','2452d079cdfe56c76987ebfdded8123d4b492d0c40dbe3c1efc379f92e1da514')
selago=read('selago53','Selago53Low.lean','ce55f5d3804b0a445195535400992126b9c086ed7c21774ba3f384877d5b635a')
lotus=read('lotus53','Lotus53Keys.lean','d5641d0daeb970362e21c5e4fb3de757d2e5e3aded270de201ca7697be83d627')
tail=read('lotus53','Lotus53Free.lean','9dd64670384b535389d3593462c2870f3f29bce64a0a4d2cafc5800a9309f725')
eye=read('eyebright','EyebrightData.lean','48e321c20072977c8514f17a177597b609ac619873fe0b349ac40c5ea9a33f93')
smooth=read('eyebright','EyebrightComplete.lean','240037af7b7940b07350475a26959c438a9b1449cd84c8b503ebeca6a5c4d356')
lilac=read('lilac53','Lilac53Data.lean','4fd3917a1e513139b7f7ac0c4ea3c4807308bcb2c30b6b78f9463a405e86e729')
h,sets=literal_eval(thymus.split('def tmxL23 : SliEntry := ')[1].splitlines()[0])
A=literal_eval(tilia.split('def tlxT : List ℕ := ')[1].splitlines()[0])
original=literal_eval(selago.split('def sgoLow23 : List (List ℕ) := ')[1].split('\n\n')[0])
assert h==(0,6,4,1,2) and A==sets[-1]==original[74]
assert len(A)==len(set(A))==13
basis=(11,17,19,53,79)
M=prod(p**e for p,e in zip(basis,h,strict=True))
x=prod(q+1 for q in A)
assert x*17==M*2**55 and M.bit_length()==60
assert all(17*x%p**i==0 and (p==17 or x%p**i==0) for p,i in zip(basis,h,strict=True))
keys=set(literal_eval(lotus.split('def lotPaid : List ℕ := ')[1].split('\n\n')[0]))
keys.update(literal_eval(lotus.split('def lotFree : Finset ℕ := ')[1].splitlines()[0]))
assert set(A)<=keys and 4*17-1 in keys
print('Low 23 mask 75',sorted(A),'vector',h)
print('Index',M.bit_length(),'support product',M,'remaining',M//gcd(M,x),'terminal supplier would be',4*17-1)
def prime(p):return p>=2 and all(p%i for i in range(2,isqrt(p)+1))
special=82483
assert all(prime(p) for p in [59,233,special])
assert special-1==6*59*233 and 59%6==233%6==5
assert not any((special-1)%t==0 and prime(t) for t in range(13,special,6))
assert '82483-1 = 6*(59*233)' in text['Supplier']
print('Exceptional parent',special,'prime divisors of its predecessor',2,3,59,233,'none eligible')
C=literal_eval(eye.split('  | primary => ')[1].split('\n  | secondary')[0])
C+=literal_eval(lilac.split('eybData .primary ++')[1].split('\n\n')[0].strip())
K=literal_eval(smooth.split('def eybKs : List ℕ := ')[1].split('\n\n')[0])
assert len(C)==len(dict(C))==168 and len(set(K))==len(K)==28
scale={q:Q(max(1000,min(1000000,w)),1000000) for q,w in C}
def y(q):return (q-scale.get(q,Q(1)))/(q+1)
def ret(q):return (q-scale[q])/q
assert all((p+1)%q for q in scale for p in A)
prices=text['Price']
rate=Q(prices.split('def trxRate : ℚ := ')[1].splitlines()[0])
assert rate==Q(1000018,1000000)
divisors=literal_eval(prices.split('∃ d ∈ ')[1].split(', 2 ≤ d')[0])
pairs=[(q,k) for q in scale for k in K if q*k%17==0 and q*k%8==4]
assert set(pairs)=={(q,k) for q in scale for k in (68,1292)}
bad=[]
for q,k in pairs:
    r=q*k-1
    if ret(q)>rate*y(r):
        assert k==68 and (r==special or any(1<d<r and r%d==0 for d in divisors))
        bad.append(r)
assert sorted(bad)==[2923,4963,8635,25363,42907,55963,73915,78403,82483]
assert [p for p in bad if prime(p)]==[special]
print(len(scale),'keys,',len(K),'multipliers,',len(pairs),'candidate pairs, rate',rate)
print('Failed comparisons',sorted(bad),'including eight composites')
assert 'def lotLoss : ℚ := 1-1/805306368' in tail
assert 'def lotTail : ℚ := llbY 131071 * (llbY 524287 * lotLoss)' in tail
assert 'llb_single' not in text['Forest']
assert 'llp_single key short pr edge' in text['Forest'] and 'trx_price pr ne rem hit' in text['Forest']
assert 'trxRate * (fmtRatio tmxL23.1 * (1+1/2^30)) <' in text['Complete']
assert 'lotTail * (∏ q ∈ tlxT.toFinset, llbY q)' in text['Complete']
assert 'tlx_complete D large cost at60' in text['Complete']
lower=y(131071)*y(524287)*(1-Q(1,805306368))*prod(y(p) for p in A)
upper=Q(2*2**60,3*M)*(1+Q(1,2**30))
assert rate*upper<lower<Q(1000025,1000000)*upper
assert (lower-rate*upper)*10**6>1
print('Exact forest floor',lower)
print('Discounted upper bound',rate*upper)
print('Strict positive difference',lower-rate*upper)
