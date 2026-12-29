"""Independent checks for Urtica53.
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
parent='Ulmus53Complete'
text={}
claims=[]
for suffix in ('Price', 'Interval', 'Complete'):
    module='Urtica53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==11
print('Urtica53',len(text),'modules,',len(claims),'theorems')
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
G=L*prod(y(q) for q in A)/(B*rate[17]*rate[53])
U=(1+Q(1,2**31))/L
assert Q(2,3)<Q(2**61,3*M)
assert lo<G<1<U<hi
print('Support vector',h,'odd product',M)
print('Selected keys',sorted(A))
print('Global ratio ceiling',B)
print('Lower coefficient',G)
print('Upper coefficient',U)
print('Positive lower slack',G-lo)
print('Positive upper slack',hi-U)
# Test both sides of the inequalities on every partition, using their
# equality values as local and global ratio bounds.
whole=set(A)
price=prod(y(q) for q in A)
count=0
for i in range(len(A)+1):
    for X in combinations(A,i):
        Y=whole-set(X)
        P=prod(y(q) for q in X)
        T=prod(y(q) for q in Y)
        assert P*T==price
        for z,u in [(17,53),(53,17)]:
            v=L*T/rate[u]
            r=B/v
            assert r*v==B and L*P<=rate[z]*r
            assert P/(rate[z]*r)==G
            m=3*z*prod(odd(q+1) for q in X)
            n=u*prod(odd(q+1) for q in Y)
            assert m*n==3*M
            assert lo*m*r < m*P/rate[z]
            assert m*P/rate[z]==m*(L*P/rate[z])/L
            count+=1
assert count==32768
print(count,'oriented partitions checked at the complementary price bound')
assert '3 * ((z : ℚ) * aubOdd (crlLabels 53) X) * urtP X / llpRate z' in text['Price']
assert '999919/1000000 * 2^k ≤ w ∧ w ≤ 1000011/1000000 * 2^k' in text['Price']
assert '1+(1:ℚ)/2^31 ≤ 1000011/1000000 * lotTail' in text['Price']
assert '999919/1000000 * R * r ≤ P' in text['Interval']
assert '2^(t-j) ≤ m * r ∧ m * r ≤ 1000011/1000000 * lotTail * 2^(t-j)' in text['Interval']
assert 'charge K 2 < t ∧ urtNear (urtWeight z (K ∩ tlxU.toFinset))' in text['Complete']
assert '(eut_binary D large).1' in text['Complete'] and '(eut_binary D large).2' in text['Complete']
