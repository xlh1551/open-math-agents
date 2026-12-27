"""Check the normalized formulas independently on exact rational subsets."""
from pathlib import Path
from ast import literal_eval
from fractions import Fraction as Q
from math import prod
from itertools import combinations
from random import Random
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
S = (11,17,19,53,79)
def val(y,s):
    a = 0
    while y%s==0:
        a += 1
        y //= s
    return a

def charge(X):
    return tuple(sum(val(q+1,s) for q in X) for s in S)
rng = Random(1052)
tests = 0
for n in range(4):
    for G in combinations(F,n):
        assert sum(charge(G))==0
        for k in range(23):
            E = set()
            for q in rng.sample(P,43):
                if rng.randrange(3)==0 and sum(charge(E|{q}))<=k:
                    E.add(q)
            X=E|set(G)
            h=list(charge(X))
            assert charge(E)==tuple(h)
            for _ in range(k-sum(h)):
                h[rng.randrange(5)]+=1
            assert sum(h)==k
            M = prod(s**e for s,e in zip(S,h))
            m=M.bit_length()
            assert m<=139
            r=Q(2**(m+1),3*M)
            go=base*r/(A**m*cap*prod(w[q] for q in G))
            original=fixed*r*prod(w[q] for q in D-X)/(A**m*cap)
            assert go*prod(1/w[q] for q in E)==original
            for j in ('primary','secondary','tertiary'):
                c = dict(array(binary,'| '+j+' => '))
                premiums=literal_eval(rate.split('| '+j+' => ')[1].splitlines()[0])
                def y(q):
                    return Q(q*10**6-c[q],(q+1)*10**6)
                def mu(v):
                    return prod(Q(10**6+t,10**6)**e for t,e in zip(premiums,v))
                tail=(1-Q(1,805306368))*y(131071)*y(524287)
                gb=tail*prod(y(q) for q in G)/(mu(h)*r*dy)
                updated=gb*prod(y(q)*mu(charge({q})) for q in E)
                residual=tuple(a-b for a,b in zip(h,charge(X)))
                assert updated==tail*prod(y(q) for q in X)/(mu(residual)*r*dy)
                tests+=1
print('All 8 free subsets across costs 0 to 22,', tests,'binary and',tests//3,'outside normalizations')
