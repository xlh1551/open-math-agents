"""Check every outer comparison and sample all four starting score identities."""
from ast import literal_eval
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
here = Path(__file__).resolve().parent
data = (here.parent/'2026-12-27-goldenrod/GoldenrodData.lean').read_text()
rates = (here.parent/'2026-12-27-feverfew/FeverfewRows.lean').read_text()
nums = (here/'GypsophilaRates.lean').read_text()
flags = [[int(x.strip(),0) for x in r.split(',')] for r in re.findall(r'⟨([^⟩]+)⟩',data)]
assert len(flags)==8
def const(s):
    return int(data.split('def gld'+s+' : ℕ := ')[1].splitlines()[0],0)
cuts = [Q(const(x),const(x+'d')) for x in 'UCZ']
num = []
for j in ('primary','secondary','tertiary'):
    expect = literal_eval(rates.split('| '+j+' => ')[1].splitlines()[0])
    factors = re.findall(r'(\d+)\^([p-t])',nums.split('| .'+j+' => ')[1].splitlines()[0])
    assert factors == [(str(10**6+x),k) for x,k in zip(expect,'pqrst')]
    num.append([int(a) for a,_ in factors])

def vectors(n,k):
    if n==0:
        yield ()
        return
    for i in range(k+1):
        for tail in vectors(n-1,k-i):
            yield (i,*tail)
def power(xs,v):
    return prod(x**a for x,a in zip(xs,v))
counts = [0]*5
checked = 0
for v in vectors(5,22):
    counts[0]+=1
    M = power([11,17,19,53,79],v)
    m = M.bit_length()
    h,k = 2*2**m,3*M
    if h>=k:
        continue
    counts[1]+=1
    n,d = power(num[0],v),10**(6*sum(v))
    a,b = 160000**m,160001**m
    scale = Q(n*b,d*a)
    if scale<cuts[0]:
        continue
    counts[2]+=1
    if scale*Q(1000045,10**6)**v[3]<cuts[1]:
        continue
    counts[3]+=1
    if scale*Q(1000040,10**6)**v[4]<cuts[2]:
        continue
    counts[4]+=1
    if counts[4]%100!=1:
        continue
    mu = [power([Q(x,10**6) for x in f],v) for f in num]
    for o,od,*bs in flags:
        assert Q(o*h*a,od*k*b)==Q(o,od)*Q(h,k)/Q(160001,160000)**m
        for j,(x,y) in enumerate(zip(bs[::2],bs[1::2])):
            assert Q(x*k*d,y*h*power(num[j],v))==Q(x,y)/(Q(h,k)*mu[j])
        checked+=1
assert counts==[80730,47215,13879,9904,7148]
print('Vector counts before and after each filter:',counts)
print('Verified four exact initial scores at',checked,'vector and free-subset pairs.')
