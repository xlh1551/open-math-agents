"""Independently enumerate the charge vectors and test every free choice.
Uses the paid rows and the constant factors from the two audited tables.
This version deliberately omits the three common preliminary tests.
"""
from collections import Counter
from itertools import combinations
from math import comb, prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError('Enable assertions')
here = Path(__file__).resolve().parent

def table(name):
    data = (here.parent / name).read_text()
    return [tuple(int(x.strip(), 0) for x in r.split(','))
            for r in re.findall(r'⟨([^⟩]+)⟩', data)]

rows = table('2026-12-27-jacaranda41/Jacaranda41Data.lean')
flags = table('2026-12-27-jonquil41/Jonquil41Data.lean')
assert len(rows) == 35 and all(len(x) == 17 for x in rows)
assert len(flags) == 16 and all(len(x) == 4 for x in flags)
rates = (here.parent / '2026-12-27-hellebore41/Hellebore41Rows.lean').read_text()
premiums = [int(a) for a in re.findall(r'if s = \d+ then (\d+)',rates)]
assert premiums == [28,25,25,3,3]

# Read the actual Lean statements. Each (p,q) prefix must occur exactly once.
blocks = []
for letter in 'ABCDEF':
    source = (here / ('Kerria41'+letter+'.lean')).read_text()
    for n, p, lo, hi in re.findall(
            r'^theorem kyr_(\d+) : jnpBatch (\d+) (\d+) (\d+) = true := by decide \+kernel$',
            source, re.M):
        assert n == f'{len(blocks):02d}'
        blocks.append((int(p), int(lo), int(hi)))
prefixes = [(p,q) for p,lo,hi in blocks for q in range(lo,hi+1)]
assert len(blocks) == 34 and prefixes == [(p,q) for p in range(14) for q in range(14-p)]
assert sum(comb(16-p-q,3) for p,q in prefixes) == comb(18,5) == 8568

def count_splits(h, o, od, x, y):
    stack = [(0,h,o,od,x,y)]
    splits = 0
    while stack:
        i,v,on,den,x,y = stack.pop()
        if on > den:
            continue
        if i == len(rows):
            assert x>y, ('unrejected subset',h,v)
            continue
        r = rows[i]
        if x*r[13] > y*r[14] or on*x*r[15] > den*y*r[16]:
            continue
        if on*x*r[7]*1000000**v[3] > den*y*r[8]*1000045**v[3]:
            continue
        if on*x*r[9]*1000000**v[4] > den*y*r[10]*1000040**v[4]:
            continue
        splits += 1
        stack.append((i+1,v,on,den,x,y))
        left = tuple(a-b for a,b in zip(v,r[2:7]))
        if min(left) >= 0:
            stack.append((i+1,left,on*r[1],den*r[0],x*r[11],y*r[12]))
    return splits

# Stars and bars with a sixth slack coordinate, independent of the bounded loops.
seen = below = nontrivial = 0
by_cost = Counter()
for dividers in combinations(range(1,19),5):
    h = tuple(b-a-1 for a,b in zip((0,)+dividers,dividers))
    seen += 1
    M = prod(p**v for p,v in zip((11,17,19,41,79),h))
    m = M.bit_length()
    x, y = 1 << (m+1), 3*M
    if x >= y:
        continue
    below += 1
    on, od = x*36000**m, y*36001**m
    numer = y*1000000**sum(h)
    denom = x*prod((1000000+a)**v for a,v in zip(premiums,h))
    for flag in flags:
        o,d = on*flag[0],od*flag[1]
        if o>d:
            continue
        n = count_splits(h,o,d,flag[2]*numer,flag[3]*denom)
        if n:
            nontrivial += 1
            by_cost[sum(h)] += n
assert (seen,below,nontrivial)==(8568,5014,11160)
assert by_cost == {7:2,8:57,9:688,10:3448,11:11123,12:39303,13:123433}
print(len(blocks),'blocks,',len(prefixes),'prefixes,',seen,'vectors,',below,'with ratio below one')
print(below*16,'free choices,',nontrivial,'nontrivial roots,',sum(by_cost.values()),'splits, no survivor')
print('Splits by cost',sorted(by_cost.items()))
