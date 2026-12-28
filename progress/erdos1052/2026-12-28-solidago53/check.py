"""Independent complete high screen, key and index checks.
Read the literal prices and two tables from the adjacent Selago53 sources.
Read the previously certified final intervals from the adjacent Senna53 source.
No imported script is executed. The transfer to actual forests is in Lean.
"""
from ast import literal_eval
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError('Enable assertions')
here = Path(__file__).resolve().parent
parent = here.parent/'2026-12-28-selago53'
if not parent.is_dir():
    parent = here.parent/'selago53'
def read(name,digest):
    data = (parent/name).read_bytes()
    assert sha256(data).hexdigest()==digest
    return data.decode()
low = read('Selago53Low.lean','ce55f5d3804b0a445195535400992126b9c086ed7c21774ba3f384877d5b635a')
high = read('Selago53High.lean','5162e7398ab2d1164c2dd8c309fd44cd3daea8ec3c0b9b3e5c3ccd06be8a98a1')
constants = read('check.py','91def23cf403401a8613ae7ed81b04f23622206c52545a682df63ae17580a790')
raw = constants.split('prices = ',1)[1].split('\nY = ',1)[0]
prices = literal_eval(raw.replace('10**9','1000000000'))
assert len(prices)==42
senna = here.parent/'2026-12-28-senna53'
if not senna.is_dir():
    senna = here.parent/'senna53'
tail = (senna/'Senna53Tail.lean').read_bytes()
assert sha256(tail).hexdigest()=='a7e0ae787f44a5de0613d95492ad755da021f8609b0dc04d20aa83bf26fce19c'
def source(suffix):
    return (here/('Solidago53'+suffix+'.lean')).read_text()
def intervals(body,key):
    text = body.split('def '+key+' : List (ℕ × ℕ) := ',1)[1].split('\n\ntheorem',1)[0]
    return literal_eval(text)
bands = {p:[] for p in range(4)}
for letter in 'ABCDEFGHIJKLMNOPQRSTUV':
    lines = re.findall(r'^theorem sldx_(\d)_(\d+) : sdqBatch false \(sgoRows false\) (\d+) (\d+) = true := by\n  decide \+kernel$',source(letter),re.M)
    assert lines
    for p,i,x,y in lines:
        group = bands[int(p)]
        assert int(i)==len(group) and int(x)<=int(y)
        group.append((int(x),int(y)))
assembly = source('Blocks')
assert 'sldxBand3 ++ (sldxBand2 ++ (sldxBand1 ++ (sldxBand0 ++ snnBlocks)))' in assembly
for p in range(4):
    assert intervals(assembly,'sldxBand'+str(p))==bands[p]
    assert [i for x,y in bands[p] for i in range(x,y+1)]==list(range(196*p,196*(p+1)))
assert [len(v) for v in bands.values()]==[15,23,25,20]
bands[4] = intervals(tail.decode(),'snnBlocks')
assert len(bands[4])==31 and [i for x,y in bands[4] for i in range(x,y+1)]==list(range(784,2549))
triples = [(a,b,c) for a in range(14) for b in range(14-a) for c in range(14-a-b)]
assert len(triples)==560
assert all(sum(x<=196*a+14*b+c<=y for x,y in bands[min(a,4)])==1 for a,b,c in triples)

def groups(text):
    return {literal_eval(h):name for h,name in re.findall(r'\((\([0-9, ]+\)),(sgo\w+\d+)\)',text)}
assert len(groups(low))==53 and max(h[0] for h in groups(low))==2
wanted = {}
for h,name in groups(high).items():
    row = high.split('def '+name+' : List (List ℕ) := ')[1].split('\n\n')[0]
    raw = literal_eval(row)
    assert all(len(F)==len(set(F)) for F in raw)
    wanted[h] = set(map(frozenset,raw))
    assert len(wanted[h])==len(raw)
assert len(wanted)==89 and sum(map(len,wanted.values()))==1313

# Recompute all finite high-branch root tests.
S = (11,17,19,53,79)
B = 10**6
rate = Q(14001,14000)
premium = [Q(B+t,B) for t in (28,25,25,3,3)]
Y = {p:Q(p*B-c,B*(p+1)) for p,c,w in prices}
W = {p:Q(w,10**9) for p,c,w in prices}
delta = 1+Q(1,2**30)
cap = Q(2,3)*delta*(1+Q(1,11**6))*(1+Q(1,17**8))**4
constant = rate**16*(1-Q(11,2**23))/cap
free = [p for p,_,_ in prices[:4]]
paid = [p for p,_,_ in prices[6:]]
def debit(p):
    n = p+1
    v = []
    for s in S:
        i = 0
        while n%s==0:
            i += 1
            n //= s
        v.append(i)
    assert n & (n-1)==0
    return tuple(v)
def powers(base,h):
    return prod(a**i for a,i in zip(base,h,strict=True))
def factor(h):
    M = powers(S,h)
    m = M.bit_length()
    return m,Q(2**(m+1),3*M)
roots = []
for k in range(5):
    for g in combinations(free,k):
        inner = prod(Y[p] for p in g+(131071,524287))*(1-Q(1,805306368))/delta
        outer = constant*prod(W[p] for p in W if p not in g)
        roots.append((frozenset(g),inner,outer))
steps = []
joint = binary = Q(1)
for p in reversed(paid):
    d = debit(p)
    c = Y[p]*powers(premium,d)
    binary *= min(1,c)
    joint *= min(1,c/W[p])
    steps.append((p,d,c,W[p],binary,joint))
steps.reverse()
seen = defaultdict(set)
splits = [0]*5
count = eligible = 0
def walk(i,v,x,y,u,w,F):
    if u>w:return
    if i==len(steps):
        if x<=y:
            assert F not in seen[h]
            seen[h].add(F)
        return
    p,d,c,z,f,g = steps[i]
    if x*f.numerator>y*f.denominator or u*x*g.numerator>w*y*g.denominator:return
    splits[min(h[0],4)] += 1
    rest = tuple(a-b for a,b in zip(v,d,strict=True))
    if min(rest)>=0:
        walk(i+1,rest,x*c.numerator,y*c.denominator,u*z.denominator,w*z.numerator,F|{p})
    walk(i+1,v,x,y,u,w,F)

for a,b,c in triples:
    for i in range(14-a-b-c):
        h = (a,b,c,i,13-a-b-c-i)
        count += 1
        m,r = factor(h)
        if r>=1:continue
        eligible += 1
        left,right = r*powers(premium,h),r/rate**m
        for F,inner,outer in roots:
            walk(0,h,*(inner/left).as_integer_ratio(),*(outer*right).as_integer_ratio(),F)
assert (count,eligible,sum(splits),sum(map(len,seen.values())))==(2380,1392,1435057,3812)
assert splits[4]==362257
assert {v:{A for A in pool if not any(F<A for F in pool)} for v,pool in seen.items()}==wanted
print('High coverage',len(triples),'triples,',count,'vectors,',eligible,'admissible')
print('First charge, intervals, splits, assignments, groups, minimal masks')
for k in (3,2,1,0,4):
    vs = [h for h in wanted if min(h[0],4)==k]
    print(k if k<4 else '4-13',len(bands[k]),splits[k],sum(len(seen[h]) for h in vs),
          len(vs),sum(len(wanted[h]) for h in vs))
print('High totals',sum(map(len,bands.values())),sum(splits),sum(map(len,seen.values())),
      len(wanted),sum(map(len,wanted.values())))
assert all(len(A)>=9 and ({7,31}<=A or {31,127}<=A or {7,127,3391}<=A)
           for pool in wanted.values() for A in pool)
for label,support,lower in [('High',wanted,54),('Low',groups(low),57)]:
    bits = [factor(h)[0] for h in support]
    assert (min(bits),max(bits))==(lower,73)
    print(label,'indices',min(bits),'through',max(bits))

three = source('Three')
special = literal_eval(three.split('def sldxExcept : ChvVector := ')[1].splitlines()[0])
keys = literal_eval(three.split('def sldxKeys : Finset ℕ := ')[1].splitlines()[0])
assert special==(3,2,3,2,3) and len(keys)==13
assert 'def sldxLimit : Finset ℕ := insert 8191 (insert 10111 sldxKeys)' in three
for h,pool in wanted.items():
    if h[0]!=3:continue
    assert factor(h)[0]<=66 and all(31 in A and len(A)>=12 for A in pool)
    if h==special:
        assert pool=={frozenset(keys|{p}) for p in (8191,10111)}
    else:
        assert all(7 in A for A in pool)
allkeys = set(free+paid)
def affordable(F):
    n = prod(q+1 for q in F)
    return all(n%s**(i+1)!=0 for s,i in zip(S,special,strict=True))
assert keys<=allkeys and affordable(keys)
assert {p for p in allkeys-keys if affordable(keys|{p})}=={7,8191,10111}
m,r = factor(special)
def ratio(F):
    return constant*r*prod(W[p] for p in allkeys-F)/rate**m
assert m==62 and W[8191]==W[10111]==1
assert ratio(keys)<1<ratio(keys|{7})
opts = {frozenset(keys|{8191}),frozenset(keys|{10111}),frozenset(keys|{8191,10111})}
assert seen[special]==opts
print('Exceptional vector',special,'index',m,'forced keys',sorted(keys))
print('The remaining selection is 8191, 10111 or both. Adding 7 fails by',
      int((ratio(keys|{7})-1)*10**6),'parts per million rounded down')
