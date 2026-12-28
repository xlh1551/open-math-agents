"""Verify the branch partition and replay each excluded path with and without cuts."""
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


new = ph["read"](here)
roots = {1651,2086,2088,2090,2092,2094,2135,2198,2200,2261,2083}
assert len(new)==341 and roots <= new
refs = Counter(i for pair in list(edges.values()) + list(cuts.values()) for i in pair)
assert refs==Counter(new-roots)
stats = ph["check"](new)
assert (stats["keys"],stats["paths"],stats["joins"],stats["references"])==(110,121,110,110)

start = bits("11111110101110011010000111001001000")
live = bits("1111111010111001101000011100100100001011000001")
front = {paths[i] for i in roots} | {live}
assert len(front)==len(roots)+1
while front!={start}:
    word = max(front,key=len)
    x = word[:-1]
    assert x[:len(start)]==start and x not in front
    front.remove(x+("true",))
    front.remove(x+("false",))
    front.add(x)
original = prefix(start)
sides = [u for i in sorted(cuts) if i in paths for u in prefix(paths[i])]
uncut = [u for i in sorted(roots) for u in prefix(paths[i])]
left = prefix(live)
assert len(original)==1083
assert Counter(sides)==Counter(uncut)
assert Counter(original)==Counter(uncut+left)
whole = pilot["walk"](uncut,[])
fields = "states scans full fast".split()
assert all(stats[k]==whole[k] for k in fields)
print("original",len(original),"excluded",len(uncut),"task 2084",len(left))
print("uncut",*fields)
print(*(whole[k] for k in fields))

low,v,masks=pilot["prev"]["cases"][12]
assert not low and tuple(v)==(0,4,3,3,2)
allowed,rows=set(),[]
for p,c,C in pilot["rows"]:
    if p>=58000:
        break
    if any(p not in M for M in masks) and allowed.issuperset(C):
        rows.append((p,C))
        allowed.add(p)
free,chosen=set(),set()
for bit,(p,C) in zip(live,rows[:len(live)],strict=True):
    if bit=="true":
        assert set(C)<=free
        free.difference_update(C)
        free.add(p)
        chosen.add(p)
assert sum(chosen.isdisjoint(M) for M in masks)==1
cost=sum(((p+1)&-(p+1)).bit_length()-1 for p in chosen)
upper=len(chosen)+59-5-cost
print("below",rows[len(live)][0],"prefix",sorted(chosen),"cost",cost,"upper",upper)
assert rows[len(live)][0]==12721
assert chosen=={37,43,73,241,373,577,607,967,1153,1213,1291,1933,2311,3001,4027,4597,4621,5323,6277,8053,9157,9241,12553}
assert (cost,upper,38-len(chosen),upper-len(chosen))==(35,42,15,19)

from fractions import Fraction as Q
from math import prod

assert (len(uncut),len(left))==(1081,2)
assert (39-len(chosen),upper-len(chosen))==(16,19)
def z(p):
    return Q(p,p+1)
def price(xs):
    return prod(map(z,xs))
base={37,43,73,241,373,577,607,967,1153,1213,1291,1933,2311,3001,4027,4597,4621}
rate=price(chosen-base)
assert rate==Q(45533798204670475459,45568798989625707136)
target=Q(prod(p**e for p,e in zip(pilot['S'],v,strict=True)),2**59)
a=target/price(chosen)
b=a*(1+Q(1,2**68))
assert a*rate==target/price(base)
d=a.denominator
assert d*(2**71)**3 <= 2**377
assert d*(2**100)**4 <= 2**759
limit=a*(1+Q(1,2**500))
assert b*z(2**71)**13<=limit<b*z(2**71)*z(2**100)**12
assert b<z(58000)**2
assert 3181 not in chosen and [C for p,C in rows if p==6361]==[[3181]]
catalogue=[p for p,_ in rows if p>=6277 and p!=6361]
assert catalogue==sorted(set(catalogue))
# Allow every positive integer for the second factor, even one below the first.
tests=[]
for p in catalogue:
    f=z(p)
    if f<=a:
        continue
    q=a//(f-a)+1
    assert f*z(q-1)<=a<b<f*z(q)
    tests.append((f*z(q)/b-1,p,q))
margin,p,q=min(tests)
assert (p,q)==(52201,32222)
ordered=min(x for x in tests if x[1]<=x[2])
assert ordered[1:]==(21487,273817)
assert len(catalogue)==57 and len(tests)==31
print("Closest ordered pair",*ordered[1:],"relative margin",float(ordered[0]))
print("Denominator bits",d.bit_length(),"eligible first factors",len(catalogue),"integer tests",len(tests))
print("Closest pair",p,q,"relative margin",float(margin))
print("Transfer margin",float(b*z(2**71)*z(2**100)**12/limit-1))
