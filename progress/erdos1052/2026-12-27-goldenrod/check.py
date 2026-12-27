"""Recompute the eight free coefficients and the three global minima."""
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
smooth = read('2026-12-27-frangipani/FrangipaniSmooth.lean')
outside = read('2026-12-27-fleabane/FleabaneData.lean')
binary = read('2026-12-27-eyebright/EyebrightData.lean')
rate = read('2026-12-27-feverfew/FeverfewRows.lean')
def array(text,prefix):
    return literal_eval(re.search(re.escape(prefix)+r'(\[[^\]]*\])',text).group(1))
P = array(smooth,'def fgpPaid : List ℕ := ')
F = [7,127,8191]
D = set(array(outside,'def flbDiscount : List ℕ := '))
rows = literal_eval(outside.split('def flbData : ')[1].split(':=')[1].split('def flbDiscount')[0].strip())
w = {q:Q(v,10**9) for b in rows for q,v,e,c in b}
w[184831] = Q(1)
assert len(P)==43 and len(D)==44 and len(set(P+F))==46
assert all(q>1 and (q in D or w[q]==1) for q in P+F)
A = Q(160001,160000)
dy = 1+Q(1,2**30)
cap = Q(2,3)*dy*(1+Q(1,11**6))*(1+Q(1,17**8))**4
fixed = A**21*(1-Q(9,2**40)-Q(1,2**21))*Q(31*61,32*62)
base = fixed*prod(w[q] for q in D)

data = (here/'GoldenrodData.lean').read_text()
keys = [tuple(int(x) for x in re.findall(r'\d+',s)) for s in
        data.split('def gldKeys')[1].split(':= [')[1].split(']')[0].strip().splitlines()]
assert len(keys)==8 and set(keys)=={G for i in range(4) for G in combinations(F,i)}
flags = [[int(x.strip(),0) for x in r.split(',')] for r in re.findall(r'⟨([^⟩]+)⟩',data)]
assert len(flags)==8
factors = []
for G,row in zip(keys,flags):
    assert len(row)==8 and min(row)>0
    o = base / (cap * prod(w[q] for q in G))
    binary_factors = []
    for mode in ('primary','secondary','tertiary'):
        c = dict(array(binary,'| '+mode+' => '))
        def y(q):
            return Q(q*10**6-c[q],(q+1)*10**6)
        b = (1-Q(1,805306368))*y(131071)*y(524287)*prod(y(q) for q in G)/dy
        binary_factors.append(b)
    assert [Q(a,b) for a,b in zip(row[::2],row[1::2])]==[o,*binary_factors]
    factors.append((o*binary_factors[0],G))

x = [int(a.strip(),0) for a in re.search(r'⟨([^⟩]+)⟩',read('2026-12-27-gloxinia/GloxiniaData.lean')).group(1).split(',')]
def const(name):
    return int(data.split('def gld'+name+' : ℕ := ')[1].splitlines()[0],0)
for label,i in zip('UCZ',[15,7,9]):
    value,G = min((a*Q(x[i],x[i+1]),G) for a,G in factors)
    assert G==tuple(F)
    assert (const(label),const(label+'d')) == (value.numerator,value.denominator)
print('Verified all 32 free coefficients. Each of the three minima is attained at',tuple(F))
