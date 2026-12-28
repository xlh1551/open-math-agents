"""Recompute both finite screens from literal prices, then check the local
Lean tables and the interval coverage for the low branch. The high-branch
calculation in this script is only an arithmetic check of the proposed table.
"""
from ast import literal_eval
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError('Enable assertions')
here = Path(__file__).resolve().parent
S = (11,17,19,53,79)
B = 10**6
# Key, binary coefficient in millionths, outside discount in billionths.
# The first four keys are free. The next two contribute to the bare tail.
prices = [
    (7,570321,804285199), (31,564469,951783516), (127,1203,992683700),
    (8191,500500,10**9), (131071,62500,10**9), (524287,500500,10**9),
    (37,503911,960663537), (43,7821,977318411), (67,31282,985327081),
    (157,571414,990464420), (211,505862,993137312), (151,46891,993531737),
    (271,562563,994823801), (241,33463,995901281), (373,20796,997397440),
    (577,503911,997547335), (607,500500,997960484), (631,10568,998631683),
    (967,500500,998735714), (1291,7844,999368757), (1087,1000,999509136),
    (1801,188477,999516449), (2311,880982,999600002), (3001,125125,999738293),
    (4027,500500,999841827), (4597,1000,999853927), (2887,31282,999867966),
    (5323,1000,999955006), (3343,1000,999986616), (4663,7821,999999846),
    (3391,525391,10**9), (5167,500500,10**9), (7207,1000,10**9),
    (10111,1000,10**9), (11551,1000,10**9), (12007,1000,10**9),
    (13567,1000,10**9), (13903,1000,10**9), (16111,1000,10**9),
    (16747,500500,10**9), (21487,1000,10**9), (49927,39063,10**9)]
Y = {p:Q(B*p-c,B*(p+1)) for p,c,w in prices}
W = {p:Q(w,10**9) for p,c,w in prices}
assert len(Y)==42
rates = [Q(B+t,B) for t in (28,25,25,3,3)]
A = Q(14001,14000)
delta = 1+Q(1,2**30)
tail = Y[131071]*Y[524287]*(1-Q(1,805306368))/delta

def debit(p):
    n = p+1
    v = []
    for q in S:
        e = 0
        while n%q==0:
            e += 1
            n //= q
        v.append(e)
    assert n & (n-1) == 0 and any(v)
    return tuple(v)

def premium(v):
    return prod(z**e for z,e in zip(rates,v,strict=True))

def amount(h):
    return prod(p**e for p,e in zip(S,h,strict=True))

def index(h):
    return 196*h[0]+14*h[1]+h[2]

def keys(low):
    skip = {31,61,241,967,3343,4597,4663,5323,13903} if low else set()
    return ([p for p,_,_ in prices[:4] if p not in skip],
            [p for p,_,_ in prices[6:] if p not in skip])

def enumerate_screen(low):
    free,paid = keys(low)
    assert len(paid)==36-7*low
    cap = Q(2,3)*delta*(1+Q(1,11**(2 if low else 6)))*(1+Q(1,17**8))**4
    outer = A**(16+6*low)*(1-Q(11,2**23))*Q(31*61,32*62)**low/cap
    outer *= prod(W[q] for q in free+paid)
    starts = []
    for flags in product((1,0),repeat=len(free)):
        G = frozenset(q for q,f in zip(free,flags,strict=True) if f)
        starts.append((G,outer/prod(W[q] for q in G),tail*prod(Y[q] for q in G)))
    # Each suffix can relax the debit constraints for separate and joint prices.
    steps = []
    left = joint = Q(1)
    for p in reversed(paid):
        c = debit(p)
        value = Y[p]*premium(c)
        assert value<1
        left *= value
        joint *= min(1,value/W[p])
        steps.append((p,c,W[p].denominator,W[p].numerator,value.numerator,value.denominator,
                      left.numerator,left.denominator,joint.numerator,joint.denominator))
    steps.reverse()
    assignments = defaultdict(set)
    work = Counter()
    count = valid = 0
    for bars in combinations(range(1,18),4):
        h = tuple(b-a-1 for a,b in zip((0,)+bars,bars+(18,),strict=True))
        code = index(h)
        assert sum(h)==13 and (code//196,code//14%14,code%14)==h[:3]
        count += 1
        M = amount(h)
        m = M.bit_length()
        ratio = Q(2**(m+1),3*M)
        if ratio>=1:continue
        valid += 1
        a,b = ratio/A**m,1/(ratio*premium(h))
        for G,outer0,binary0 in starts:
            u,v = a*outer0,b*binary0
            stack = [(0,h,u.numerator,u.denominator,v.numerator,v.denominator,0)]
            while stack:
                i,t,x,d,y,e,mask = stack.pop()
                if x>d:continue
                if i==len(steps):
                    if y<=e and (not low or t[0]==0):
                        F = G.union(p for j,p in enumerate(paid) if mask>>j & 1)
                        assert F not in assignments[h]
                        assignments[h].add(F)
                    continue
                p,c,a1,a2,b1,b2,f,g,r,s = steps[i]
                if y*f>e*g or x*y*r>d*e*s:continue
                work[code] += 1
                stack.append((i+1,t,x,d,y,e,mask))
                rem = (t[0]-c[0],t[1]-c[1],t[2]-c[2],t[3]-c[3],t[4]-c[4])
                if min(rem)>=0:
                    stack.append((i+1,rem,x*a1,d*a2,y*b1,e*b2,mask | (1<<i)))
    assert (count,valid)==(2380,1392)
    assert sum(work.values())==(323404 if low else 1435057)
    assert sum(map(len,assignments.values()))==(3954 if low else 3812)
    return assignments,work

def read(tag):
    return (here/('Selago53'+tag+'.lean')).read_text()

def compare_groups(low):
    tag = 'Low' if low else 'High'
    text = read(tag)
    sizes = (53,1045,57) if low else (89,1313,54)
    parsed = re.findall(r'^def (sgo'+tag+r'\d+) : List \(List ℕ\) := (\[.*?\])\n\n',text,re.S|re.M)
    masks = {name:literal_eval(raw) for name,raw in parsed}
    entries = re.findall(r'\((\([0-9, ]+\)),(sgo'+tag+r'\d+)\)',text)
    groups = {literal_eval(h):masks[key] for h,key in entries}
    assert len(parsed)==len(entries)==len(masks)==len(groups)==sizes[0]
    assert {k for h,k in entries}==set(masks)
    assert sum(map(len,groups.values()))==sizes[1]
    bits = [amount(h).bit_length() for h in groups]
    assert (min(bits),max(bits))==(sizes[2],73)
    assignments,work = enumerate_screen(low)
    assert set(assignments)==set(groups)
    for h,lst in groups.items():
        assert all(len(A)==len(set(A)) for A in lst)
        chosen = set(map(frozenset,lst))
        assert len(chosen)==len(lst)
        if low:
            assert all(len(A)>=8 and (7 in A or {67,157}<=A) for A in chosen)
        pool = assignments[h]
        assert chosen=={A for A in pool if not any(F<A for F in pool)}
        assert all(any(A<=F for A in chosen) for F in pool)
    print(tag,'2380 vectors, 1392 admissible,',sum(work.values()),'splits,',
          sum(map(len,assignments.values())),'assignments,',len(groups),'groups,',sizes[1],'minimal masks')
    print(tag,'dyadic indices from',min(bits),'to',max(bits))
    return work

def intervals(work):
    entries = []
    for letter in 'ABCDEFG':
        matches = re.findall(r'^theorem (sgo_\d+) : sdqBatch true \(sgoRows true\) (\d+) (\d+) = true := by\n  decide \+kernel$',read(letter),re.M)
        assert matches
        for name,lo,hi in matches:
            assert name=='sgo_%02d'%len(entries) and int(lo)<=int(hi)
            entries.append((int(lo),int(hi)))
    assembly = read('Complete')
    literal = assembly.split('def sgoBlocks : List (ℕ × ℕ) := ',1)[1].split('\n\ntheorem',1)[0]
    assert literal_eval(literal)==entries
    assert len(entries)==33
    assert [j for lo,hi in entries for j in range(lo,hi+1)]==list(range(2549))
    triples = [(p,q,r) for p in range(14) for q in range(14-p) for r in range(14-p-q)]
    assert len(triples)==560 and sum(14-sum(t) for t in triples)==2380
    assert all(sum(lo<=index(t)<=hi for lo,hi in entries)==1 for t in triples)
    totals = [sum(work[x] for x in range(lo,hi+1)) for lo,hi in entries]
    assert sum(totals)==323404
    print('Low branch',len(entries),'intervals covering all',len(triples),
          'affordable triples, largest interval',max(totals),'splits')

if __name__=='__main__':
    low_work = compare_groups(True)
    intervals(low_work)
    compare_groups(False)
    print('High table checked arithmetically. No high interval decisions in this package.')
