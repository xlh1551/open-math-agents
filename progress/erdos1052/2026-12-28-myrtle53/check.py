"""Check the universal catalogue by a sieve and independent prime factorizations."""
from ast import literal_eval
from collections import Counter
from math import isqrt, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError('Enable assertions')
here = Path(__file__).resolve().parent
src = (here/'Myrtle53Data.lean').read_text()

def field(name):
    return literal_eval(src.split('def '+name+' :')[1].split(':=')[1].split('\ndef ')[0].strip())

rows, divs, P = map(field,['myxUniverse','myxDivs','myxP'])
special = {2,11,17,19,53,79}
bound = 58000
# Mark composites with a prime factor. Every unmarked entry from 2 is prime.
factor = list(range(bound+1))
for p in range(2,isqrt(bound)+1):
    if factor[p]==p:
        for k in range(p*p,bound+1,p):
            factor[k] = p

def decomposition(n):
    powers = Counter()
    while n>1:
        powers[factor[n]] += 1
        n //= factor[n]
    return powers

# Work from the factorization of p+1, rather than from the candidate list.
table = {}
for p in range(2,bound):
    if p%6!=1 or p in special|{7,31} or factor[p]!=p:
        continue
    powers = decomposition(p+1)
    children = sorted(powers.keys()-special)
    if all(q in table and powers[q]==1 for q in children):
        table[p] = (powers[2],children)
assert [(q,*values) for q,values in table.items()]==rows
assert len(table)==153 and prod(table)==P and 127 in table
assert len(set(divs))==len(divs)==35 and all(2<=d<bound and factor[d]==d for d in divs)
B = P*prod(special)**15
survivors = {p for p in range(1,bound,6) if B%(p+1)==0}
assert {1,7,31}<=survivors
composite = {p for p in survivors if p!=1 and factor[p]!=p}
assert len(composite)==383
assert all(any(d<p and p%d==0 for d in divs) for p in composite)
assert survivors-composite-{1,7,31}==set(table)
counts = Counter(len(children) for _,children in table.values())
assert counts=={0:43,1:87,2:23}
print('Verified',len(table),'rows,',P.bit_length(),'bits in the prime product')
print('Rows with 0, 1 and 2 ordinary children',counts[0],counts[1],counts[2])
print('Shift-divisibility test retained',len(survivors),'values, including 1, 7, 31 and',len(composite),'composites')
print('Every composite has a proper divisor in the supplied list')
