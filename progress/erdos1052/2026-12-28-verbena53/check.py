"""Independent checks for Verbena53.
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
parent='Valeriana53Complete'
text={}
claims=[]
for suffix in ('Data', 'Block0', 'Block1', 'Block2', 'Block3', 'Block4', 'Block5', 'Block6', 'Block7', 'Block8', 'Block9', 'Block10', 'Block11', 'Block12', 'Block13', 'Block14', 'Block15', 'Block16', 'Block17', 'Block18', 'Block19', 'Sound', 'Classification', 'Complete'):
    module='Verbena53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==34
print('Verbena53',len(text),'modules,',len(claims),'theorems')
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
vac=read('vaccinium53','Vaccinium53Data.lean','07611bf2abaa161689a72cf34efd2ec76d485ae23015e56533a13b85ccb3607e')
val=read('valeriana53','Valeriana53Interval.lean','8b98de8e79e8fa320e8d816f1da4e8fbd55decc1aecce1b282ff865edff5fbde')
assert 'if b then 999848 else 999919' in val
data=text['Data']
rows=literal_eval(vac.split('def vacRows : List VacRow := ')[1].splitlines()[0])
assert len(rows)==12
for name,src in [('vac31',vac),('vac37',vac),('vrb13567',data)]:
    rows.append(literal_eval(src.split('def '+name+' : VacRow := ')[1].splitlines()[0]))
assert sorted(q for q,_,_ in rows)==A+[13567]
assert all(d>0 and odd(q+1)*y(q)==Q(a,d) for q,a,d in rows)
pairs={q:(a,d) for q,a,d in rows}
assert 'vrbReject b a d || decide ((Z,Y) ∈ vrbAllowed b)' in data
assert 'valLo b*d' in data and '1000011*d*2^Nat.log2' in data
opt,plain=data.split('if b then ',1)[1].split('\n\ndef vrb13567')[0].split('  else ')
def powerset(L):
    for i in range(len(L)+1):
        yield from combinations(L,i)
def rank(x,extra):
    return (2+extra if len(x[1])>=14 else 2 if extra and len(x[1])>5 else 1)
def less(x,y):
    return x!=y and x[0]<=y[0] and x[1]<=y[1]
blocks=total=0
for extra,table in enumerate((plain,opt)):
    keys=A+[13567]*extra
    budget=[17] if extra else [17,53]
    lower=Q(999848,s) if extra else lo
    states=[]
    print('Optional 13567',bool(extra),'lower',lower,'upper',hi)
    for Z in powerset(budget):
        if not Z: continue
        base=3*prod(Z)/prod(rate[z] for z in Z)
        assert str(base) in data
        hits=[]
        tests=[0]*(2**(len(keys)-12))
        for X in powerset(keys):
            code=sum(1<<i for i,q in enumerate((37,31,13567)) if q in X)
            tests[code]+=1
            # A direct rational calculation with the unreduced inputs.
            m=3*prod(Z)*prod(odd(q+1) for q in X)
            w=m*prod((y(q) for q in X),start=Q(1))/prod(rate[z] for z in Z)
            k=(w.numerator//w.denominator).bit_length()-1
            assert 0<=k and 2**k<=w<2**(k+1)
            good=[j for j in (k,k+1) if lower*2**j<=w<=hi*2**j]
            # Separately run the integer cutoff with Lean's row fractions.
            a=base.numerator*prod(pairs[q][0] for q in X)
            d=base.denominator*prod(pairs[q][1] for q in X)
            j=(s*a//(int(s*lower)*d)).bit_length()-1
            assert j>=0 and lower*2**j<=w<lower*2**(j+1)
            assert good==([j] if s*a<=1000011*d*2**j else [])
            if good:
                hits.append(j)
                states.append((set(Z),set(X)))
        assert all(c==4096 for c in tests)
        for i in range(len(tests)):
            assert 'decide +kernel' in text['Block'+str(blocks+i)]
        print('  residual',Z,'blocks',blocks,'through',blocks+len(tests)-1,'checked',sum(tests),'shifts',hits)
        total+=sum(tests)
        blocks+=len(tests)
    assert states==literal_eval(table.strip())
    assert len(states)==(13 if extra else 11) and states[-1]==(set(budget),set(keys))
    # Dynamic programming over strict inclusions, independent of the Lean rank.
    states.sort(key=lambda x:len(x[0])+len(x[1]))
    depths=[]
    counts=[]
    edges=0
    for i,x in enumerate(states):
        pred=[j for j,y in enumerate(states) if less(y,x)]
        assert all(j<i and rank(states[j],extra)<rank(x,extra) for j in pred)
        assert 0<rank(x,extra)<=2+extra
        edges+=len(pred)
        h=1+max((depths[j] for j in pred),default=0)
        depths.append(h)
        counts.append(sum(counts[j] for j in pred if depths[j]==h-1) if pred else 1)
    height=max(depths)
    longest=sum(c for d,c in zip(depths,counts,strict=True) if d==height)
    print('  states',len(states),'strict comparisons',edges,'height',height,'longest chains',longest)
    assert (edges,height,longest)==((17,3,5) if extra else (10,2,10))
assert total==81920 and blocks==20
assert 'vrbRank b x < vrbRank b y' in text['Classification']
assert '(k = 3 → 13567 ∈ lotChosen n S) ∧ p^k = padicValNat 2 n' in text['Complete']
print('All',total,'subsets in',blocks,'blocks checked')
