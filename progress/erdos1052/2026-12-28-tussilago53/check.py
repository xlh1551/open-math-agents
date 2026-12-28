"""Independent finite examples for the two closed forests and their prices.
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
parent='Tulipa53Complete'
text={}
claims=[]
for suffix in ('Closed','Price','Complete'):
    module='Tussilago53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==18
print('Tussilago53',len(text),'modules,',len(claims),'theorems')
tail=read('lotus53','Lotus53Free.lean','9dd64670384b535389d3593462c2870f3f29bce64a0a4d2cafc5800a9309f725')
eye=read('eyebright','EyebrightData.lean','48e321c20072977c8514f17a177597b609ac619873fe0b349ac40c5ea9a33f93')
lilac=read('lilac53','Lilac53Data.lean','4fd3917a1e513139b7f7ac0c4ea3c4807308bcb2c30b6b78f9463a405e86e729')
debit=read('lilac53','Lilac53Rows.lean','da25d730945d47f47da70898b5a0272a6369c10355be6c756c594469c06dc2c0')
keys=read('lotus53','Lotus53Keys.lean','d5641d0daeb970362e21c5e4fb3de757d2e5e3aded270de201ca7697be83d627')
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
def valuation(z,p):
    v=0
    while z%p==0:
        z//=p
        v+=1
    return v
pool=set(literal_eval(keys.split('def lotPaid : List ℕ := ')[1].split('\n\n')[0]))
pool.update(literal_eval(keys.split('def lotFree : Finset ℕ := ')[1].splitlines()[0]))
assert len(pool)==40
def prime(p):return p>1 and all(p%d for d in range(2,isqrt(p)+1))
def subsets(X):
    for i in range(len(X)+1):
        for Y in combinations(sorted(X),i):yield set(Y)
support=set(premiums)
rates={p:Q(s+w,s) for p,w in premiums.items()}
roots={43,883,6571,22153,39877,131071}
H=roots|{7,13,31,127,157}
assert all(q%6==1 and prime(q) for q in H) and H.isdisjoint(support)
children={q:{p for p in H if (q+1)%p==0} for q in H}
for q in H:
    z=q+1
    for p in support|{2}:z//=p**valuation(z,p)
    assert z==prod(children[q])
    assert sum(q in children[r] for r in H)==int(q not in roots)
def forest(F):
    K={q for q in H if F%q==0}
    while True:
        T=K.union(*(children[q] for q in K))
        if T==K:return K
        K=T
def terminal(K):return {q for q in K if not children[q]&K}
def charge(K,p):return sum(valuation(q+1,p) for q in K)
def ratio(K):return prod((Q(q,q+1) for q in K),start=Q(1))
def odd(K):return prod(p**charge(K,p) for p in support)
def price(K,X):
    debit=prod((rates[p]**(charge(K,p)-charge(X,p)) for p in support),start=Q(1))
    return L*prod((y(q) for q in X),start=Q(1)),debit*ratio(K)
full=terminal(H)
A=full&pool
assert A=={7,31,43,127,157} and full-A=={131071,22153}
print('Synthetic ordinary graph, no claim of a perfect number')
print('Roots',sorted(roots),'edges',[(q,p) for q in sorted(H) for p in sorted(children[q])])
print('Selected',sorted(A),'unselected terminals',sorted(full-A))
count=0
for Y in subsets(roots):
    W=forest(prod(Y))
    V=H-W
    X=W&A
    assert W&roots==Y and V==forest(prod(roots-Y))
    for K,B in [(W,X),(V,A-X)]:
        assert all(children[q]<=K for q in K)
        assert terminal(K)==K&full and terminal(K)&pool==B
        assert 2**charge(K,2)*odd(K)*ratio(K)==prod(K&roots)
        lower,upper=price(K,B)
        assert lower<=upper
    assert odd(W)*odd(V)==odd(H) and ratio(W)*ratio(V)==ratio(H)
    assert all(charge(W,p)+charge(V,p)==charge(H,p) for p in support|{2})
    count+=1
assert count==64
print('All',count,'root subsets checked,',2*count,'prices and exact balances')
for q,p in [(883,17),(6571,53)]:
    K=forest(q)
    assert q%8==3 and q not in pool and p%3==2 and charge(K,p)>charge(K&A,p)
print('Sample spare labels',[(883,17),(6571,53)])
orders={}
for t in (7,13,19,31):
    z=(2**t+1)//3
    assert prime(t) and prime(z) and z not in orders
    orders[z]=next(i for i in range(1,t+1) if pow(-2,i,z)==1)
    assert orders[z]==t
print('Sample prime quotients and orders',sorted(orders.items()))
assert 'tul_root D (tus_inside D div no qm)' in text['Closed']
assert 'Disjoint (arnForest n S t) (arnForest n S u)' in text['Closed']
assert 'tusBound W X ∧ tusBound (anchorForest n S \\ W) (lotChosen n S \\ X)' in text['Price']
assert 'llp_complete D shape C (Subset.refl K) sel' in text['Price']
assert 'llpRate s ^ (charge K s - charge X s)' in text['Price']
assert 'charge (K ∩ lotChosen n S) z < charge K z' in text['Complete']
assert '(3:ℚ) * aubOdd S K * arnRatio K * 2^charge K 2 = 2^t+1' in text['Complete']
