"""Independent finite audit of the index-sixty count and fixed binary set.
Usage: python3 -B check.py [ROOT]. The default ROOT is the package parent.
The transfers from the hypotheses and the prime count are proved in Lean.
"""
from ast import literal_eval
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from itertools import combinations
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
parent='Trifolium53Complete'
text={}
claims=[]
for suffix in ('Gap','Count','Parity','Primes','Complete'):
    module='Trigonella53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==19
print('Trigonella53',len(text),'modules,',len(claims),'theorems')
thymus=read('thymus53','Thymus53Rows.lean','0ec4e7d7afdb41f5c1deaf48def0d078acb6210c55a7aa2e1de7250a59cc47e9')
tilia=read('tilia53','Tilia53Rows.lean','2452d079cdfe56c76987ebfdded8123d4b492d0c40dbe3c1efc379f92e1da514')
trifolium=read('trifolium53','Trifolium53Rows.lean','eaf7ca78e25114df5b213662f883ac1744ff41d2a64195b512857bc1568d6c2d')
kerria=read('kerria53','Kerria53Bound.lean','36771584e4c9c76437d95cb3a7dda363be9a92b55db5daad17e0d39f5198e60c')
clover=read('clover','CloverComplete.lean','0692772a445508486a9e8b87a8e532ffd5254491993b70457303b1c0f34de2f2')
h,[A]=literal_eval(thymus.split('def tmxH50 : SliEntry := ')[1].splitlines()[0])
assert h==(1,6,2,3,1) and A==literal_eval(tilia.split('def tlxU : List ℕ := ')[1].splitlines()[0])
X=literal_eval(trifolium.split('def trfKeys : List ℕ := ')[1].splitlines()[0])
B=literal_eval(trifolium.split('def trfNext : Finset ℕ := ')[1].splitlines()[0])
assert len(X)==len(set(X))==10 and len(B)==13 and max(X)<2887<=min(B) and max(B)<9600
assert 'def trfBase := trfKeys.toFinset' in trifolium
assert '(5+k)^16 ≤ 2^70 ∧ (70+16*h)*2^k ≤ 16*1564160' in kerria
M=prod(p**i for p,i in zip((11,17,19,53,79),h,strict=True))
assert M.bit_length()==60
U=Q(M,2**60)
def ratio(X):return prod((Q(p,p+1) for p in X),start=Q(1))
W=U/ratio(X)
R=2**28
j,k,hbit=21,12,377
assert W.denominator.bit_length()==119 and W.denominator*R**(j-k)<=2**hbit
assert (5+k)**16<=2**70 and (70+16*hbit)*2**k<=16*1564160
assert '2^377' in text['Gap'] and '(R := 2^28) (k := 12) (h := 377)' in text['Count']
print('Reduced target after',X,W)
print('Denominator cap',W.denominator*R**(j-k),'<= 2^377. Reserve',k+1,'at least',R)
print('Optional keys',sorted(B))
print('Size, subsets, above strict lower target, rejected by upper test')
closest=[]
for m in range(len(B)+1):
    choices=list(combinations(sorted(B),m))
    if m>j-(k+1):continue
    floor=Q(R,R+1)**(k+1)*Q(9600,9601)**(j-m-(k+1))
    strict=[(Y,ratio(Y)) for Y in choices if W<ratio(Y)]
    gaps=[(r*floor-W*(1+Q(1,2**500)),Y) for Y,r in strict]
    assert min(gaps)[0]>0
    closest.append(min(gaps))
    print(m,len(choices),len(strict),sum(g>0 for g,Y in gaps))
gap,Y=min(closest)
assert gap>Q(95,10**8)
print('Closest upper rejection',list(Y),'normalized gap greater than 0.95 ppm')
assert '(y*((9600+1)^(21-m-13)*((2^28)+1)^13)*(a*(2^500+1))).blt' in text['Gap']
assert '(x*(9600^(21-m-13)*(2^28)^13)*(d*2^500))' in text['Gap']
assert 'kdn_floor size (nrx_lower P 9600) (tgn_reserve D large cost at60 few)' in text['Count']
forced=literal_eval(clover.split('def clvForced : Finset ℕ := ')[1].splitlines()[0])
fixed=forced.union(A,{2,3})
assert max(forced)<2887 and len(fixed)==20 and fixed.isdisjoint(set(X).union(B))
assert 'insert 2 (insert 3 (clvForced ∪ tlxU.toFinset))' in text['Primes']
tests=[(p,t) for p in sorted(fixed) for t in range(13,p+1,6) if (p-1)%t==0]
assert all(pow(2,t,p)!=p-1 for p,t in tests)
assert 'tgn_test r key (t/6)' in text['Primes'] and 'arn_complete D large' in text['Primes']
assert all(p**2%3==1 for p in (11,17,19,53,79))
assert M%3==2**60%3==1
assert 'theorem tgn_mod_three' in text['Parity'] and 'tgn_even (eq.symm.trans' in text['Parity']
assert '(kdnOutside n S false).card % 2 = 1' in text['Parity']
possible=[m for m in range(len(X)+j+1,56) if (M*2**(5+m)-2**60)%3==0]
assert possible==list(range(33,56,2))
print('Odd outside cardinality from balance modulo three')
outside=min(possible)
total=len(fixed)+2+5+outside
assert outside==33 and total==60
assert '33 ≤ (kdnOutside n S false).card ∧ 60 ≤ n.primeFactors.card' in text['Complete']
print('Fixed binary primes',sorted(fixed),len(tests),'power tests, no exceptions')
print('Lower bounds',outside,'outside ordinary,',len(fixed)+2,'binary including 2,',total,'total')
