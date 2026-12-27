"""Recompute all 1,247 natural entries against the exact suffix products."""
from pathlib import Path
from ast import literal_eval
from fractions import Fraction as Q
from math import prod
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
base = Path(__file__).resolve().parent.parent
def source(name):
    return ((Path(__file__).resolve().parent if name.startswith('./') else base) / name).read_text()
def array(s, prefix):
    return literal_eval(re.search(re.escape(prefix)+r'(\[[^\]]*\])',s).group(1))
P = array(source('2026-12-27-frangipani/FrangipaniSmooth.lean'),'def fgpPaid : List ℕ := ')
rows = literal_eval(source('2026-12-27-fleabane/FleabaneData.lean').split('def flbData : ')[1].split(':=')[1]
                    .split('def flbDiscount')[0].strip())
inv = {q:Q(10**9,v) for b in rows for q,v,e,c in b}
inv[184831] = Q(1)
prices = source('2026-12-27-eyebright/EyebrightData.lean')
rates = source('2026-12-27-feverfew/FeverfewRows.lean')
cost = source('2026-12-27-gazania/GazaniaCost.lean')
tau = [Q(cost.split('def gzn'+s+' : ℚ := ')[1].splitlines()[0]) for s in ('53','79')]
assert tau == [Q(1000045,10**6),Q(1000040,10**6)]
S = (11,17,19,53,79)
def val(y,s):
    k = 0
    while y%s==0:
        k+=1
        y//=s
    return k
debit = {q:tuple(val(q+1,s) for s in S) for q in P}
credit = []
for m in ('primary','secondary','tertiary'):
    c = dict(array(prices,'| '+m+' => '))
    premiums = literal_eval(rates.split('| '+m+' => ')[1].splitlines()[0])
    table = {}
    for q in P:
        mu = prod(Q(10**6+t,10**6)**v for t,v in zip(premiums,debit[q]))
        table[q] = Q(q*10**6-c[q],(q+1)*10**6)*mu
        assert table[q] > 0 and inv[q]>=1
    credit.append(table)

def suffix(table):
    z=[Q(1)]
    for q in reversed(P):
        z.insert(0,z[0]*min(1,table[q]))
    return z
L=[suffix(t) for t in credit]
U=[suffix({q:t[q]*inv[q] for q in P}) for t in credit]
D=[suffix({q:credit[0][q]*inv[q]*t**debit[q][s] for q in P}) for s,t in enumerate(tau,3)]
assert len(P)==43 and len(set(P))==43

data = Path(__file__).with_name('GloxiniaData.lean').read_text()
rows = [(int(k),[int(x.strip(),0) for x in v.split(',')])
        for k,v in re.findall(r'-- (\d+)\s+⟨([^⟩]+)⟩',data)]
assert [k for k,v in rows]==P
for i,(q,v) in enumerate(rows):
    assert len(v)==29 and min(v)>=0 and tuple(v[2:7])==debit[q]
    assert v[1]>0 and Q(*v[:2])==1/inv[q]
    assert min(v[8::2])>0
    want=[d[i] for d in D]
    for j,t in enumerate(credit):
        want.extend([t[q],L[j][i],U[j][i]])
    assert [Q(x,y) for x,y in zip(v[7::2],v[8::2])]==want
print('Checked all 43 paid rows and 215 charges, 172 prices and 344 suffix products.')
