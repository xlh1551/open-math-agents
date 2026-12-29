"""Independent checks for Vaccinium53.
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
parent='Urtica53Complete'
text={}
claims=[]
for suffix in ('Data', 'Bare', 'Bareb', 'First', 'Second', 'Sound', 'Complete'):
    module='Vaccinium53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==19
print('Vaccinium53',len(text),'modules,',len(claims),'theorems')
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
print('Vector',h,'keys',A)
data=text['Data']
rows=literal_eval(data.split('def vacRows : List VacRow := ')[1].splitlines()[0])
piv=[literal_eval(data.split(f'def vac{q} : VacRow := ')[1].splitlines()[0]) for q in [31,37]]
assert len(rows)==12 and [q for q,_,_ in piv]==[31,37]
assert sorted(q for q,_,_ in rows+piv)==A
for q,a,b in rows+piv:
    assert Q(a,b)==odd(q+1)*y(q)
seeds={17:(120000,2353),53:(159000000,1000003)}
for z,(a,b) in seeds.items():
    assert Q(a,b)==3*z/rate[z]
    assert f'(3:ℚ) * {z} / llpRate {z} = {a}/{b}' in data
assert '1000011 * b * 2^Nat.log2 (1000000*a / (999919*b)) < 1000000*a' in data
assert 'rows.foldr (fun r f a b => f a b && f (a*r.2.1) (b*r.2.2)) vacReject' in data
for suffix,z,p in [('Bare',17,0),('Bareb',53,0),('First',53,31),('Second',53,37)]:
    a,b=seeds[z]
    if p:a,b=f'({a} * vac{p}.2.1)',f'({b} * vac{p}.2.2)'
    assert f'vacScan vacRows {a} {b} = true' in text[suffix]
assert '¬urtNear ((a:ℚ)/b * ∏ q ∈ X, vacCoeff q)' in text['Sound']
assert '31 ∈ X ∨ 37 ∈ X' in text['Complete'] and '31 ∈ X ∧ 37 ∈ X' in text['Complete']
assert 'IsPrimePow (padicValNat 2 n) ∧' in text['Complete']
assert 'p.Prime ∧ 31 ≤ p ∧ p % 6 = 1 ∧ 0 < k ∧ p^k = padicValNat 2 n' in text['Complete']
assert '61 ≤ kdnM n S' in text['Complete']
pivots={31,37}
B=[q for q in A if q not in pivots]
assert len(B)==12
def direct(X,d):
    w=3*d*prod((odd(q+1)*y(q) for q in X),start=Q(1))/rate[d]
    assert w>1
    k=(w.numerator//w.denominator).bit_length()-1
    assert 2**k<=w<2**(k+1)
    return [j for j in (k,k+1) if lo*2**j<=w<=hi*2**j]
# Reconstruct the scan from the reduced factors in the Lean table.
coeff={q:(a,b) for q,a,b in rows+piv}
def integer(X,d):
    a,b=seeds[d]
    for q in X:
        u,v=coeff[q]
        a,b=a*u,b*v
    m=(s*a//(999919*b)).bit_length()-1
    assert m>=0 and 999919*b*2**m<=s*a<999919*b*2**(m+1)
    return [m] if s*a<=1000011*b*2**m else []
def submasks(keys):
    for k in range(len(keys)+1):
        yield from combinations(keys,k)
results={}
for d in (17,53):
    accepted=[]
    full=reject=0
    for Y in submasks([31,37]):
        skip=(len(Y)>0 if d==17 else len(Y)==2)
        cells=0
        for Z in submasks(B):
            full+=1
            X=tuple(sorted((*Y,*Z)))
            K=direct(X,d)
            assert K==integer(X,d)
            if not skip:
                reject+=1
                assert not K
            if K:
                cells+=1
                assert len(K)==1
                accepted.append((K[0],X))
        print('Spare',d,'pivots',list(Y),'admissible',cells)
    assert full==16384 and reject==(4096 if d==17 else 12288)
    assert len(accepted)==3
    results[d]=accepted
    print('Spare',d,'full subsets',full,'needed for conflict',reject)
    for k,X in sorted(accepted):print('  exponent',k,'keys',list(X))
assert all(pivots.intersection(X) for _,X in results[17])
assert all(pivots.issubset(Y) for _,Y in results[53])
assert all(set(X)&set(Y) for _,X in results[17] for _,Y in results[53])
print('Spare 17 requires 31 or 37. Spare 53 requires both. Disjointness fails.')
