"""Recover the subtree at 1520 and check branch 1283 against the uncut traversal."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
src = here.parent / "2026-12-28-phlox53" / "check.py"
if not src.exists():
    src = here.parent / "phlox53" / "check.py"
assert sha256(src.read_bytes()).hexdigest() == "72bfd092bb079bfee640253697a54da0aa089d8b092cc34724b3ed79739d1a12"
ph = run_path(str(src))
pilot = ph["pilot"]
edges, cuts, paths, prefix = (ph[k] for k in ("edges","cuts","paths","prefix"))

def bits(s):
    assert set(s) <= set("01")
    return tuple("true" if b=="1" else "false" for b in s)


old = ph["read"](ph["sibling"]("sanguinaria53"))
new = ph["read"](here)
assert len(old)==452 and new==set(range(986,1284)) | {1285,1287,1519,1520}
assert edges[1285]==(1283,1284) and edges[1287]==(1285,1286)
assert edges[1519]==(1518,1287) and edges[1520]==(1519,985)

def tree(i):
    yield i
    for j in edges[i] if i in edges else cuts[i]:
        assert j<i
        yield from tree(j)

assert Counter(tree(1283))==Counter(range(986,1284))
assert Counter(tree(1520))==Counter(range(977,1521))
for i in tree(1520):
    if i in edges:
        a,b = edges[i]
        assert paths[a]==paths[i]+("false",) and paths[b]==paths[i]+("true",)
    else:
        assert all(j in ph["keys"] for j in cuts[i])
stats = ph["check"](new)
assert stats["paths"]==123 and stats["joins"]==126 and stats["keys"]==stats["references"]==53

def starts(i):
    return Counter(u for j in tree(i) if j in cuts and j in paths for u in prefix(paths[j]))

h = bits("11111110101110011010000111")
assert paths[1283]==h+bits("10100") and paths[1520]==h+bits("1")
taken = prefix(paths[1283])
assert len(taken)==637 and Counter(taken)==starts(1283)
direct = pilot["walk"](taken,[])
fields = "states scans full fast".split()
assert all(stats[k]==direct[k] for k in fields)
print("task 1283 roots",*fields)
print(len(taken),*(direct[k] for k in fields))
whole = prefix(paths[1520])
assert Counter(whole)==starts(1520)
print("task 1520",len(whole),"roots",len(whole)-len(taken),"previously excluded")
skip = h+bits("00100")
surviving = prefix(skip)
assert len(surviving)==2166
assert Counter(prefix(h))==Counter(surviving+whole)+sum((starts(i) for i in (1623,2454,2456,2562)),Counter())
print("task 2453 remains with",len(surviving),"starting states")

from fractions import Fraction as Q
from math import prod

src = dict(pilot, cases=pilot["prev"]["cases"])
low,h,M=src["cases"][12]
assert not low and tuple(h)==(0,4,3,3,2)
seen,rows=set(),[]
for p,c,C in src["rows"]:
    if p>=58000:
        break
    if any(p not in s for s in M) and seen.issuperset(C):
        rows.append((p,c,frozenset(C)))
        seen.add(p)
key="".join("1" if b=="true" else "0" for b in reversed(skip))
W,F,paid=set(),set(),0
for bit,(p,c,C) in zip(key[::-1],rows):
    if bit=="1":
        assert F.issuperset(C)
        F.difference_update(C)
        F.add(p)
        W.add(p)
        paid+=c
assert W=={37,43,73,241,373,577,607,967,1153,1213,1291,1933,2311,3001,4027,4597,4621,5323}
assert len(W)==18 and paid==30 and rows[len(key)][0]==6277
assert 3181 not in W and 6361+1==2*3181 and all(3181%i for i in range(2,57))
assert [C for p,c,C in rows if p==6361]==[frozenset({3181})]
catalogue=[p for p,c,C in rows if p>=6277 and p!=6361]
assert catalogue[:4]==[6277,6781,6793,7207]
print("Task 2453 prefix",sorted(W),"paid",paid,"rows after filtering",len(catalogue))

U=Q(prod(p**e for p,e in zip(src["S"],h,strict=True)),2**59)
z=lambda p:Q(p,p+1)
price=lambda W:prod(map(z,W))
a=U/price(W)
b=a*(1+Q(1,2**68))
lo=a*z(5323)
hi=b*z(5323)
A,B,C,D=lo.numerator,lo.denominator,hi.numerator,hi.denominator
assert A==542497643326587290280279869056612458137282509
assert B==542941898789436872465705819216136954359840768
assert C==160117042992577954877237774617482037492252512003126377435889035213
assert D==160248164061802492861513105487598581398385248409137781222993297408
den1=a.denominator*(2**31)**7
den2=a.denominator*58000**2*2**144*15000**3
assert den1<=2**377 and den2<=2**377
upper=a*(1+Q(1,2**500))
first=price(catalogue[:4])*z(58000)**2*z(2**31)**13
second=z(15000)**4*z(6277)**2*z(2**31)**13
third=b*z(2**72)**13
assert min(first,second,third)>upper
print("Residual ratio",a,"denominator bits",a.denominator.bit_length(),den1.bit_length(),den2.bit_length())
print("Margins ppm",float((first/upper-1)*10**6),float((second/upper-1)*10**6))
print("Final relative margin",float(third/upper-1))
stats=Counter()
margins=[]
def visit(i,k,x,y,path):
    stats['calls']+=1
    assert k==6-len(path) and Q(x,y)==z(5323)*price(path)
    if k==1:
        if A*y>=B*x:
            stats['terminal_under']+=1
            return
        p=A*y//(B*x-A*y)+1
        assert Q(x,y)*z(p-1)<=lo<hi<Q(x,y)*z(p)
        assert y*(p+1)*C < x*p*D
        stats['integers']+=1
        margins.append((Q(x,y)*z(p)/hi-1,path+[p]))
        return
    if i==len(catalogue):
        stats['empty']+=1
        return
    p=catalogue[i]
    if A*y>=B*x or y*(p+1)**k*C < x*p**k*D:
        stats['cut']+=1
        return
    visit(i+1,k,x,y,path)
    visit(i+1,k-1,x*p,y*(p+1),path+[p])
visit(0,6,5323,5324,[])
print("Scan",dict(stats))
closest,witness=min(margins)
print("Closest relative margin",float(closest),"at",witness)
assert stats==dict(calls=9899,cut=797,integers=3831,terminal_under=322)
assert closest>0 and witness==[6277,6781,7207,8053,16381,115799329]
