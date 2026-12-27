"""Exact tests of the suffix comparisons and both feasible transitions."""
from pathlib import Path
from ast import literal_eval
from fractions import Fraction as Q
from math import prod
from random import Random
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
base = Path(__file__).resolve().parent.parent
def source(name):
    return ((Path(__file__).resolve().parent if name.startswith('./') else base) / name).read_text()
def array(s, prefix):
    return literal_eval(re.search(re.escape(prefix)+r'(\[[^\]]*\])',s).group(1))
P = array(source('2026-12-27-hydrangea41/Hydrangea41Smooth.lean'),'def hyrPaid : List ℕ := ')
rows = literal_eval(source('2026-12-27-hibiscus41/Hibiscus41Weights.lean').split('def hbwData : ')[1].split(':=')[1]
                    .split('def hbwDiscount')[0].strip())
inv = {q:Q(10**9,v) for b in rows for q,v,e,c in b}
for q in P:
    if q>=36000:
        inv[q]=Q(1)
prices = source('2026-12-27-hellebore41/Hellebore41Data.lean')
rates = source('2026-12-27-hellebore41/Hellebore41Rows.lean')
cost = source('./Ixia41Cost.lean')
tau = [Q(cost.split('def ixb'+s+' : ℚ := ')[1].splitlines()[0]) for s in ('41','79')]
assert tau == [Q(1000045,10**6),Q(1000040,10**6)]
S = (11,17,19,41,79)
def val(y,s):
    k = 0
    while y%s==0:
        k+=1
        y//=s
    return k
debit = {q:tuple(val(q+1,s) for s in S) for q in P}
c = dict(array(prices,'def hlbData : List (ℕ × ℕ) := '))
premiums = [int(v) for v in re.findall(r'if s = \d+ then (\d+)',rates)]
assert premiums == [28,25,25,3,3]
table = {}
for q in P:
    mu = prod(Q(10**6+t,10**6)**v for t,v in zip(premiums,debit[q]))
    table[q] = Q(q*10**6-c[q],(q+1)*10**6)*mu
    assert table[q] > 0 and inv[q]>=1
credit = [table]
def suffix(table):
    z=[Q(1)]
    for q in reversed(P):
        z.insert(0,z[0]*min(1,table[q]))
    return z
L=[suffix(t) for t in credit]
U=[suffix({q:t[q]*inv[q] for q in P}) for t in credit]
D=[suffix({q:credit[0][q]*inv[q]*t**debit[q][s] for q in P}) for s,t in enumerate(tau,3)]
assert len(P)==35 and len(set(P))==35
rng=Random(770104)
take=skip=0
for trial in range(60):
    picked=set()
    cap=13
    for q in rng.sample(P,len(P)):
        d=sum(debit[q])
        if d<=cap and rng.randrange(3)==0:
            picked.add(q)
            cap-=d
    v=[sum(debit[q][i] for q in picked) for i in range(5)]
    o=Q(1)/prod(inv[q] for q in picked)
    b=[Q(1)/prod(t[q] for q in picked) for t in credit]
    for i,q in enumerate(P):
        assert o<=1 and all(x*l[i]<=1 and o*x*u[i]<=1 for x,l,u in zip(b,L,U))
        assert all(o*b[0]*d[i]<=t**v[s] for s,(d,t) in enumerate(zip(D,tau),3))
        if q not in picked:
            skip+=1
            continue
        take+=1
        v=[x-y for x,y in zip(v,debit[q])]
        assert min(v)>=0
        o*=inv[q]
        b=[x*t[q] for x,t in zip(b,credit)]
    assert o==1 and b==[1] and v==[0]*5
print('Checked 35 suffix rows, 1 binary and 2 adjusted comparisons per state')
print('Exact feasible paths',take,'inclusions,',skip,'skips, all final scores equal one')
