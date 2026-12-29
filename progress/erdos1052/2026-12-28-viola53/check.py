"""Independent checks for Viola53.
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
parent='Veronica53Complete'
text={}
claims=[]
for suffix in ('Boost', 'Price', 'Tables', 'Band', 'Parents', 'Middle', 'Complete'):
    module='Viola53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==19
print('Viola53',len(text),'modules,',len(claims),'theorems')
tail=read('lotus53','Lotus53Free.lean','9dd64670384b535389d3593462c2870f3f29bce64a0a4d2cafc5800a9309f725')
eye=read('eyebright','EyebrightData.lean','48e321c20072977c8514f17a177597b609ac619873fe0b349ac40c5ea9a33f93')
lilac=read('lilac53','Lilac53Data.lean','4fd3917a1e513139b7f7ac0c4ea3c4807308bcb2c30b6b78f9463a405e86e729')
debit=read('lilac53','Lilac53Rows.lean','da25d730945d47f47da70898b5a0272a6369c10355be6c756c594469c06dc2c0')
smooth=read('eyebright','EyebrightComplete.lean','240037af7b7940b07350475a26959c438a9b1449cd84c8b503ebeca6a5c4d356')
data=read('verbena53','Verbena53Data.lean','9e3cce363c260e3abbcc97fcd39727ebf7e4c75e92e04235deb753d8b5122cdc')
C=literal_eval(eye.split('  | primary => ')[1].split('\n  | secondary')[0])
C+=literal_eval(lilac.split('eybData .primary ++')[1].split('\n\n')[0].strip())
assert len(C)==len(dict(C))==168
s=10**6
scale={q:max(1000,min(s,w)) for q,w in C}
def y(q):return Q(q*s-scale.get(q,s),s*(q+1))
def P(X):return prod(y(q) for q in X)
def ratio(X):return prod(Q(q,q+1) for q in X)
def odd(n):return n//(n&-n)
def prime(n):return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def boost(q):return Q(q,q+1)/y(q)
def floor(d):return Q(d-2,d)
assert 'def lotLoss : ℚ := 1-1/805306368' in tail
assert 'def lotTail : ℚ := llbY 131071 * (llbY 524287 * lotLoss)' in tail
L=y(131071)*y(524287)*(1-Q(1,805306368))
assert 'if s = 17 then 25' in debit
R=Q(s+25,s)
beta=Q(s+11,s)*L
g=Q(s+41,s)
assert 1+Q(1,2**31)<beta<1+Q(1,s)
opt,plain=data.split('if b then ',1)[1].split('\n\ndef vrb13567')[0].split('  else ')
def less(x,y):return x!=y and x[0]<=y[0] and x[1]<=y[1]
def triples(table):
    return [(i,j,k) for i,x in enumerate(table) for j,y in enumerate(table) if less(x,y)
                 for k,z in enumerate(table) if less(y,z)]
assert triples(literal_eval(plain.strip()))==[]
states=literal_eval(opt)
chains=triples(states)
assert chains==[(0,6,12),(0,8,12),(0,9,12),(0,11,12),(2,10,12)]
assert all(Z=={17} for Z,_ in states)
print('Optional chains by zero-based row number',chains)
A,B,C=(states[i][1] for i in (0,2,10))
def level(X,j):
    m=17*prod(odd(p+1) for p in X)
    assert all(prime(q) for q in X)
    lo=L*P(X)/R
    feasible=[i for i in range((3*m).bit_length()) if 2**i<=3*m and 3*m*lo<=beta*2**i]
    assert feasible==[j]
    assert 3*m<2**(j+1) and beta*2**(j-1)*R<3*m*L*P(X)
    target=Q(2**j,3*m)
    print('Keys',sorted(X),'M',m,'shift',j,'target',target)
    return target
TA=level(A,23)
TB=level(B,22)
TC=level(C,38)
def report(name,x,minppm):
    assert x-1>Q(minppm,s)
    print(name,'relative excess',x-1)
report('Middle forest bound',L*P(C-B)*TB/(beta*TC),56)
report('Discounted lower price',g*L*P(A)/(R*beta*TA),0)
report('Small vertex obstruction',TA/(ratio(A)*Q(1700,1701)),0)
assert {p for p in A if p<=1700}=={43}
assert 2*43*1700==146200
def allowed(k):
    for p in [2,11,17,19,53,79]:
        while k%p==0:k//=p
    return k==1
ks=[k for k in range(2,2000,6) if allowed(k)]
assert ks==literal_eval(smooth.split('def eybKs : List ℕ := ')[1].split('\n\n')[0])
assert len(ks)==28
rows=[(43,5503),(2311,4621),(4621,9241),(9241,18481)]
forced=A.copy()
for q,h in rows:
    assert q in forced and q>=43 and boost(q)>=g
    assert floor(q*2000)*boost(q)>=g and floor(146200)*boost(q)>=g
    possible=[]
    composite=[]
    for k in ks:
        r=q*k-1
        if y(r)*boost(q)>=g:continue
        if not prime(r):
            factors=[d for d in [5,7,23,31,37] if 1<d<r and r%d==0]
            assert factors
            composite.append((r,factors[0]))
        else:possible.append(r)
    print('Child',q,'possible parents',possible,'composites and divisors',composite)
    assert possible==([5503,6793] if q==43 else [h])
    assert [r for r in possible if (r+1)%79]==[h]
    forced.add(h)
assert 6793 not in A and 6794%79==0
assert forced=={43,2311,13567,5503,4621,9241,18481}
report('Forced product obstruction',TA/ratio(forced),1)
print(len(ks)*len(rows),'short multiplier tests. All arithmetic checks passed.')
tables=text['Tables']
def definition(name):
    return literal_eval(tables.split('def vla'+name+' : Finset ℕ := ')[1].splitlines()[0])
assert (A,B,C,forced)==tuple(definition(n) for n in ['A','B','C','Forced'])
assert rows==literal_eval(tables.split('def vlaRows : List (ℕ × ℕ) := ')[1].splitlines()[0])
assert 'def vlaG : ℚ := 1000041/1000000' in tables
assert 'def vlaBeta : ℚ := 1000011/1000000 * lotTail' in tables
assert '∃ d ∈ [5,7,23,31,37]' in tables
assert 'if p = q then llbBoost q / g else llbBoost p' in text['Boost']
assert '0 < g' in text['Price'] and 'llbY r * llbBoost q < g' in text['Price']
assert 'vlaT X j ≤ arnRatio K ∧ arnRatio K ≤ vlaBeta * vlaT X j' in text['Band']
assert 'p = 43 ∨ 1700 < p' in text['Parents']
assert 'lotTail * urtP' in text['Middle']
assert 'p.Prime ∧ 163 ≤ p ∧ p % 6 = 1' in text['Complete']
assert '(padicValNat 2 n = p ∨ padicValNat 2 n = p^2)' in text['Complete']
