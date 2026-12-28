"""Check the high tail, table and equality case against the adjacent Selago53
sources. No proof transfer is assumed by this arithmetic computation.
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
def source(suffix):
    return (here/('Senna53'+suffix+'.lean')).read_text()
intervals = []
for letter in 'ABCDEF':
    lines = re.findall(r'^theorem (snn_\d+) : sdqBatch false \(sgoRows false\) (\d+) (\d+) = true := by\n  decide \+kernel$',source(letter),re.M)
    assert lines
    for name,x,y in lines:
        assert name=='snn_%02d'%len(intervals) and int(x)<=int(y)
        intervals.append((int(x),int(y)))
text = source('Tail').split('def snnBlocks : List (ℕ × ℕ) := ',1)[1].split('\n\ntheorem',1)[0]
assert len(intervals)==31 and literal_eval(text)==intervals
assert [i for x,y in intervals for i in range(x,y+1)]==list(range(784,2549))
triples = [(a,b,c) for a in range(4,14) for b in range(14-a) for c in range(14-a-b)]
assert len(triples)==220
assert all(sum(x<=196*a+14*b+c<=y for x,y in intervals)==1 for a,b,c in triples)

def groups(text):
    return {literal_eval(h):name for h,name in re.findall(r'\((\([0-9, ]+\)),(sgo\w+\d+)\)',text)}
assert len(groups(low))==53 and max(h[0] for h in groups(low))==2
assert len(groups(high))==89
bound = source('Bound')
five = literal_eval(bound.split('def snnFive : ChvVector := ')[1].splitlines()[0])
keys = literal_eval(bound.split('def snnKeys : Finset ℕ :=')[1].split('\n\n')[0].strip())
vectors = literal_eval(bound.split('def snnVectors : List ChvVector :=')[1].split('\n\n')[0]
                       .strip().replace('snnFive',str(five)))
assert five==(5,3,2,0,3) and len(vectors)==4 and len(keys)==14
wanted = {}
for h,name in groups(high).items():
    if h[0]<4:continue
    row = high.split('def '+name+' : List (List ℕ) := ')[1].split('\n\n')[0]
    wanted[h] = set(map(frozenset,literal_eval(row)))
assert set(vectors)==set(wanted) and max(h[0] for h in wanted)==5
assert [h for h in vectors if h[0]==5]==[five] and wanted[five]=={frozenset(keys)}

# Recompute all finite high-branch root tests with first charge at least four.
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
splits = count = eligible = 0
def walk(i,v,x,y,u,w,F):
    global splits
    if u>w:return
    if i==len(steps):
        if x<=y:
            assert F not in seen[h]
            seen[h].add(F)
        return
    p,d,c,z,f,g = steps[i]
    if x*f.numerator>y*f.denominator or u*x*g.numerator>w*y*g.denominator:return
    splits += 1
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
assert count==715 and splits==362257 and sum(map(len,seen.values()))==59
assert {v:{A for A in pool if not any(F<A for F in pool)} for v,pool in seen.items()}==wanted
assert seen[five]=={frozenset(keys)}
print(len(intervals),'high intervals covering',len(triples),'triples,',count,'vectors,',eligible,'admissible')
print(splits,'splits,',sum(map(len,seen.values())),'assignments,',len(wanted),'vectors,',
      sum(map(len,wanted.values())),'minimal masks')
print('Low maximum 2. High tail',sorted(wanted))

# Only one extra key can fit the debit. Its outside price exceeds the cap.
allkeys = set(free+paid)
def affordable(F):
    n = prod(q+1 for q in F)
    return all(n%s**(i+1)!=0 for s,i in zip(S,five,strict=True))
assert keys<=allkeys and affordable(keys)
assert {p for p in allkeys-keys if affordable(keys|{p})}=={241}
m,r = factor(five)
def ratio(F):
    return constant*r*prod(W[p] for p in allkeys-F)/rate**m
assert m==57 and ratio(keys)<1<ratio(keys|{241})
print('Charge five, dyadic index',m,'exact selected keys',sorted(keys))
print('Extra key 241 fails by',int((ratio(keys|{241})-1)*10**6),'parts per million rounded down')
