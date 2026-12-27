"""Independently enumerate the charge vectors and test every free choice.
Uses the paid rows and the constant factors from the two audited tables.
This version deliberately omits the three common preliminary tests.
"""
from ast import literal_eval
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

rows = table('2026-12-27-gloxinia/GloxiniaData.lean')
flags = table('2026-12-27-goldenrod/GoldenrodData.lean')
assert len(rows) == 43 and all(len(x) == 29 for x in rows)
assert len(flags) == 8 and all(len(x) == 8 for x in flags)
rates = (here.parent / '2026-12-27-feverfew/FeverfewRows.lean').read_text()
premiums = [literal_eval(rates.split('| '+m+' => ')[1].splitlines()[0])
            for m in ('primary', 'secondary', 'tertiary')]

# Read the actual Lean statements. Each (p,q) prefix must occur exactly once.
blocks = []
for letter in 'ABCDEFG':
    source = (here / ('Hawthorn'+letter+'.lean')).read_text()
    for n, p, lo, hi in re.findall(
            r'^theorem haw_(\d+) : gypBatch (\d+) (\d+) (\d+) = true := by decide \+kernel$',
            source, re.M):
        assert n == f'{len(blocks):02d}'
        blocks.append((int(p), int(lo), int(hi)))
prefixes = [(p,q) for p,lo,hi in blocks for q in range(lo,hi+1)]
assert len(blocks) == 42 and prefixes == [(p,q) for p in range(23) for q in range(23-p)]
assert sum(comb(25-p-q,3) for p,q in prefixes) == comb(27,5) == 80730

def count_splits(h, o, od, b):
    stack = [(0,h,o,od,b)]
    splits = 0
    while stack:
        i,v,on,den,modes = stack.pop()
        if on > den:
            continue
        if i == len(rows):
            assert any(x > y for x,y in modes), ('unrejected subset', h, v)
            continue
        r = rows[i]
        impossible = False
        for a,(x,y) in zip((11,17,23), modes):
            if x*r[a+2] > y*r[a+3] or on*x*r[a+4] > den*y*r[a+5]:
                impossible = True
                break
        if impossible:
            continue
        x,y = modes[0]
        if on*x*r[7]*1000000**v[3] > den*y*r[8]*1000045**v[3]:
            continue
        if on*x*r[9]*1000000**v[4] > den*y*r[10]*1000040**v[4]:
            continue
        splits += 1
        stack.append((i+1,v,on,den,modes))
        left = tuple(x-y for x,y in zip(v,r[2:7]))
        if min(left) >= 0:
            inc = [(x*r[a],y*r[a+1]) for a,(x,y) in zip((11,17,23),modes)]
            stack.append((i+1,left,on*r[1],den*r[0],inc))
    return splits

# Stars and bars with a sixth slack coordinate, independent of the bounded loops.
seen = below = nontrivial = 0
by_cost = Counter()
for dividers in combinations(range(1,28),5):
    h = tuple(b-a-1 for a,b in zip((0,)+dividers,dividers))
    seen += 1
    M = prod(p**v for p,v in zip((11,17,19,53,79),h))
    m = M.bit_length()
    x, y = 1 << (m+1), 3*M
    if x >= y:
        continue
    below += 1
    on, od = x*160000**m, y*160001**m
    numer = y*1000000**sum(h)
    denominators = [x*prod((1000000+a)**v for a,v in zip(t,h)) for t in premiums]
    for flag in flags:
        o, d = on*flag[0], od*flag[1]
        if o > d:
            continue
        binary = [(flag[i]*numer,flag[i+1]*z) for i,z in zip((2,4,6),denominators)]
        n = count_splits(h,o,d,binary)
        if n:
            nontrivial += 1
            by_cost[sum(h)] += n
assert (seen,below,nontrivial)==(80730,47215,3406)
assert by_cost == {21:3853,22:73251}
print(len(blocks),'blocks,',len(prefixes),'prefixes,',seen,'vectors,',below,'with ratio below one')
print(below*8,'free choices,',nontrivial,'nontrivial roots,',sum(by_cost.values()),'splits, no survivor')
print('Splits by cost',sorted(by_cost.items()))
