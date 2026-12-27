"""Recompute the sixteen free-subset coefficients and the three global minima."""
from pathlib import Path
from ast import literal_eval
from fractions import Fraction as Q
from math import prod
from itertools import combinations
import re

if not __debug__:
    raise RuntimeError('Run with assertions enabled')
here = Path(__file__).resolve().parent
def read(name):
    return (here.parent/name).read_text()
smooth = read('2026-12-27-hydrangea41/Hydrangea41Smooth.lean')
outside = read('2026-12-27-hibiscus41/Hibiscus41Weights.lean')
binary = read('2026-12-27-hellebore41/Hellebore41Data.lean')
def array(text,prefix):
    return literal_eval(re.search(re.escape(prefix)+r'(\[[^\]]*\])',text).group(1))
P = array(smooth,'def hyrPaid : List ℕ := ')
F = [7,31,127,8191]
D = set(array(outside,'def hbwDiscount : List ℕ := '))
rows = literal_eval(outside.split('def hbwData : ')[1].split(':=')[1].split('def hbwDiscount')[0].strip())
w = {q:Q(v,10**9) for b in rows for q,v,e,c in b}
for q in P+F:
    if q>=36000:
        w[q]=Q(1)
assert len(P)==35 and len(D)==28 and len(set(P+F))==39
assert all(q>1 and (q in D or w[q]==1) for q in P+F)
A = Q(36001,36000)
dy = 1+Q(1,2**30)
cap = Q(2,3)*dy*(1+Q(1,11**6))*(1+Q(1,17**8))**4
fixed = A**15*(1-Q(10,2**20))
base = fixed*prod(w[q] for q in D)
data = (here/'Jonquil41Data.lean').read_text()
keys = [tuple(int(x) for x in re.findall(r'\d+',s)) for s in
        data.split('def jctKeys')[1].split(':= [')[1].split(']')[0].strip().splitlines()]
assert len(keys)==16 and set(keys)=={G for i in range(5) for G in combinations(F,i)}
flags = [[int(x.strip(),0) for x in r.split(',')] for r in re.findall(r'⟨([^⟩]+)⟩',data)]
assert len(flags)==16
factors = []
for G,row in zip(keys,flags):
    assert len(row)==4 and min(row)>0
    o = base / (cap * prod(w[q] for q in G))
    c = dict(array(binary,'def hlbData : List (ℕ × ℕ) := '))
    def y(q):
        return Q(q*10**6-c[q],(q+1)*10**6)
    b = (1-Q(1,805306368))*y(131071)*y(524287)*prod(y(q) for q in G)/dy
    assert [Q(a,d) for a,d in zip(row[::2],row[1::2])]==[o,b]
    factors.append((o*b,G))

x = [int(a.strip(),0) for a in re.search(r'⟨([^⟩]+)⟩',read('2026-12-27-jacaranda41/Jacaranda41Data.lean')).group(1).split(',')]
def const(name):
    return int(data.split('def jct'+name+' : ℕ := ')[1].splitlines()[0],0)
for label,i in zip('UCZ',[15,7,9]):
    value,G = min((a*Q(x[i],x[i+1]),G) for a,G in factors)
    assert G==tuple(F)
    assert (const(label),const(label+'d')) == (value.numerator,value.denominator)
print('Verified all 32 free coefficients. Each of the three minima is attained at',tuple(F))
