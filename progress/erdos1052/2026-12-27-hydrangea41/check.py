"""Check the common 39-key selection, terminal prices and free tail."""
from pathlib import Path
from ast import literal_eval
from math import isqrt, prod
from fractions import Fraction as Q
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
here = Path(__file__).resolve().parent
smooth = (here/'Hydrangea41Smooth.lean').read_text()
outside = (here/'../2026-12-27-hibiscus41/Hibiscus41Weights.lean').read_text()
binary = (here/'../2026-12-27-hellebore41/Hellebore41Data.lean').read_text()
rate = (here/'../2026-12-27-hellebore41/Hellebore41Rows.lean').read_text()
def array(text,prefix):
    return literal_eval(re.search(re.escape(prefix)+r'(\[[^\]]*\])',text).group(1))
paid, other, divs = [array(smooth,'def '+tag+' : List ℕ := ')
                     for tag in ('hyrPaid','hyrOther','hyrDivs')]
free = literal_eval(re.search(r'def hyrFree : Finset ℕ := (\{[^}]*\})',smooth).group(1))
rows = literal_eval(outside.split('def hbwData : ')[1].split(':=')[1].split('def hbwDiscount')[0].strip())
w = {q:v for b in rows for q,v,e,c in b}
assert len(set(paid)) == len(paid) == 35
assert free == {7,31,127,8191} and len(set(paid)|free)==39
assert paid == sorted(paid,key=lambda q:(w.get(q,10**9),q))
assert {q for q in set(paid)|free if w.get(q,10**9)==10**9} == {10111,11551,12007,13903,14431,21487,22303,41983,49927,53791,8191}

S = (11,17,19,41,79)
B = 10**6
def powers(p):
    u = 1
    while u<=B:
        yield u
        u *= p
# Construct the smooth products one prime at a time.
V = {1}
for s in (2,)+S:
    V = {k*t for k in V for t in powers(s) if k*t<=B}
C = {y-1 for y in V if (y-1)%6==1 and any(y%s==0 for s in S)}
remaining = set(paid)|set(other)
assert len(V)==654 and len(C)==257 and len(remaining)==72 and remaining<=C
assert len(divs)==43 and all(any(2<=d<q and q%d==0 for d in divs) for q in C-remaining)
assert all(all(q%d for d in range(2,isqrt(q)+1)) for q in remaining)
print(len(V),'smooth shifts,',len(C),'paid candidates,',len(C-remaining),'composite witnesses')
def val(y,s):
    i=0
    while y%s==0:
        y//=s
        i+=1
    return i

co = dict(array(binary,'def hlbData : List (ℕ × ℕ) := '))
P = [(int(s),int(r)) for s,r in re.findall(r'if s = (\d+) then (\d+)',rate)]
assert P==list(zip(S,(28,25,25,3,3)))
mu = {s:1+Q(a,B) for s,a in P}
assert min(mu.values())*Q(B,B+2)>=1
def y(q):
    return Q(q*B-co.get(q,B),B*(q+1))
def e(q,s):
    return 2 if (q,s)==(19843,11) else int((q+1)%s==0)
assert len(other)==37
for q in other:
    assert all(e(q,s)<=val(q+1,s) for s in S)
    assert y(q)*prod(mu[s]**e(q,s) for s in S)>=1
actual = {q for q in remaining if y(q)*prod(mu[s]**val(q+1,s) for s in S)<1}
assert actual==set(paid)
assert all(0<y(q)<=1 for q in free|{131071,524287})
print(len(actual),'discounted paid keys,',len(other),'residual prices verified')
assert {2**i-1 for i in range(3,30,2) if
        not any(1<d<2**i-1 and (2**i-1)%d==0 for d in (7,23,47,31,233))} == free|{131071,524287}
assert 2*Q(1,2**31)/(1-Q(1,4))==Q(1,805306368)
print('39 common keys and free loss 1/805306368 verified, including the free key 31')
