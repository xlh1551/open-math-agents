"""Direct arithmetic audit of Spiraea53. The inputs are adjacent Myrtle53
and Selago53 Lean files. No sibling scripts are executed.
"""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
import re,sys

if not __debug__:
    raise RuntimeError('Enable assertions')
here = Path(__file__).resolve().parent
root = Path(sys.argv[1]) if len(sys.argv)>1 else here.parent
def read(package,file,digest):
    folder = root/('2026-12-28-'+package)
    if not folder.is_dir():
        folder = root/package
    raw = (folder/file).read_bytes()
    assert sha256(raw).hexdigest()==digest
    return raw.decode()
src = read('myrtle53','Myrtle53Data.lean','5669fe204d9608cb9eb3481480d229ab77baedf4323fdbafd88fd3a7961c2abf')
universe = literal_eval(src.split('def myxUniverse : List MyxRow := ')[1].split('\ndef ')[0].strip())
assert len(universe)==153
assert [p for p,c,C in universe]==sorted(set(p for p,c,C in universe))
low = read('selago53','Selago53Low.lean','ce55f5d3804b0a445195535400992126b9c086ed7c21774ba3f384877d5b635a')
high = read('selago53','Selago53High.lean','5162e7398ab2d1164c2dd8c309fd44cd3daea8ec3c0b9b3e5c3ccd06be8a98a1')
def groups(text):
    return {literal_eval(raw):name for raw,name in re.findall(r'\((\([0-9, ]+\)),(sgo\w+\d+)\)',text)}
H,G = groups(high),groups(low)
assert len(H)==89 and len(G)==53
S = 11,17,19,53,79
def amount(h):
    return prod(p**i for p,i in zip(S,h,strict=True))
def bits(h):
    return amount(h).bit_length()

def local(name):
    return (here/('Spiraea53'+name+'.lean')).read_text()
data = local('Data')
groups_used = {}
for name,raw,key in re.findall(r'^def (sprx\d+) : SliEntry := \((\([0-9,]+\)),(sgoHigh\d+)\)$',data,re.M):
    h = literal_eval(raw)
    assert H[h]==key and name[4:]==key[7:]
    masks = literal_eval(high.split('def '+key+' : List (List ℕ) := ')[1].split('\n\n')[0])
    assert masks and all({7,31}<=set(A) for A in masks)
    groups_used[name]=(h,list(map(frozenset,masks)))
names = data.split('def sprxCases : List SliEntry := [')[1].split(']')[0].split(',')
assert list(groups_used)==names and len(names)==8
for name in names:
    assert f'theorem sprx_ready_{name[4:]} : sliReady {name} := by\n  unfold sliReady\n  decide +kernel' in data+local('Tables')
    assert f'theorem sprx_{name[4:]} : paeCheck paePlain 0 false {name}.1 {name}.2 = true := by\n  decide +kernel' in local('Tests')
pairs = literal_eval(data.split('def sprxPairs : List (ChvVector × ℕ) := ')[1].split('\n\n')[0])
assert len(pairs)==len(set(pairs))==len(set(m for h,m in pairs))==5
removed = {h for h,pool in groups_used.values()}
assert Counter(h[0] for h in removed)=={3:7,2:1}
assert {h for h in removed if h[0]==2}=={(2,5,4,0,2)}
rest = {h for h in H if h[0]<=3}-removed
assert {h for h in H if h[0]<=3 and h not in rest}==removed
assert {(h,bits(h)) for h in rest if h[0]==3}==set(pairs)
assert all(58<=m<=64 and 1<=h[1]<=3 and min(h)>=1 and max(h)<=4 for h,m in pairs)
assert (min(map(bits,rest)),max(map(bits,rest)))==(58,73)
assert (min(map(bits,G)),max(map(bits,G)))==(57,73)
assert {h for h in G if bits(h)==57}=={(1,7,3,1,1)}
assert {h for h in G if bits(h)==73}=={(0,2,2,1,8)}
assert {h for h in rest if bits(h)==73}=={(0,0,3,5,5)}

# The suffix lower bound is rounded down independently at each step.
L,scale,D = 22000,2**62,2**500
far = Q(2**28,2**28+1)**11
terminal = [int(scale*far*Q(L,L+1)**e) for e in range(51)]
def direct(j,u,v):
    assert 0<v<u
    for k in range(15,7,-1):
        H = (1564160*16//2**k-70)//16
        if j<=k:
            if u<=2**H:return 'count'
            continue
        R = 2**min(120,max(H-(u-1).bit_length(),0)//(j-k))
        if R<L or u*R**(j-k)>2**H:continue
        c = j-k-1
        assert 0<=c<L and k<j<=R
        y = u*D*(R-k-1)
        z = v*(D+1)*R
        if (L+1-c)*y>(L+1)*z:return 'price'
        if z<u*D*(R-j):
            lo = max(L,v//(u-v)+1)
            top = min(R,c*y//(y-z))
            if top<=lo or c==0:return 'empty'
    raise AssertionError(('Positive fuel required',j,u,v))

def check(h,masks):
    a,m = amount(h),bits(h)
    assert 16<=m<=66
    d = 2**m
    idx = {}
    rows = []
    for p,c,C in universe:
        if p>=L:break
        assert (p+1)%2**(c+1)==2**c and all(q<p and (p+1)%q==0 for q in C)
        allowed = sum(1<<i for i,A in enumerate(masks) if p not in A)
        if allowed and all(q in idx for q in C):
            idx[p] = len(rows)
            rows.append((p,c,sum(1<<idx[q] for q in C),allowed))
    tables = [terminal]
    for p,c,_,_ in reversed(rows):
        prev = tables[-1]
        tables.append(prev[:c]+[min(x,p*y//(p+1)) for x,y in zip(prev[c:],prev)])
    tables.reverse()
    todo = [(0,m-16,1,1,0,(1<<len(masks))-1)]
    stats = Counter()
    while todo:
        i,e,x,y,free,live = todo.pop()
        stats['visits'] += 1
        if x*d<=y*a or x*d*tables[i][e]*D>y*a*scale*(D+1):continue
        if i==len(rows):
            frac = Q(x*d,y*a)
            stats[direct(e+11,frac.numerator,frac.denominator)] += 1
            stats['leaves'] += 1
            continue
        p,c,kids,allowed = rows[i]
        todo.append((i+1,e,x,y,free,live))
        if e>=c and kids&free==kids and live&allowed:
            todo.append((i+1,e-c,x*p,y*(p+1),(free^kids)|(1<<i),live&allowed))
    return stats

print('Group, vector, masks, visits, direct leaves')
counts = Counter()
for name,(h,masks) in groups_used.items():
    result = check(h,masks)
    counts.update(result)
    print(name,h,len(masks),result['visits'],result['leaves'])
assert counts['visits']==16346 and counts['leaves']==63
assert sum(counts[k] for k in ('count','price','empty'))==counts['leaves']
print('Zero fuel suffices for',counts['leaves'],'leaves in',counts['visits'],'visits')
print('Count, price, empty interval cuts',counts['count'],counts['price'],counts['empty'])
print('Charge-three vector and index pairs',pairs)
print('Uniform indices 57 through 73. High indices 58 through 73.')
