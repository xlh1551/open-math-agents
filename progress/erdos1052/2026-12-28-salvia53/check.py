"""Recover the subtree at 976 and compare 852 with an uncut traversal."""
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


old=set()
for tag in ("perilla53","petunia53","phlox53","poppy53","rosemary53"):
    old.update(ph["read"](ph["sibling"](tag)))
new=ph["read"](here)
assert len(new)==434 and new.isdisjoint(old)
assert paths[852]==bits("1111111010111001101001011100000")
assert paths[976]==bits("1111111010111001101001")
def tree(i):
    yield i
    for j in edges[i] if i in edges else cuts[i]:
        assert j<i
        yield from tree(j)

assert Counter(tree(976))==Counter(range(977))
assert Counter(tree(852))==Counter(range(428,853))
assert new==set(range(428,853)) | {854,856,857,859,860,874,930,974,976}
assert (new-set(tree(852)))<=set(edges)
assert all(j in new for i in new if i in cuts for j in cuts[i])
for i in tree(976):
    if i in edges:
        l,r=edges[i]
        assert paths[l]==paths[i]+("false",) and paths[r]==paths[i]+("true",)
    else:
        assert all(j in ph["keys"] for j in cuts[i])
stats=ph["check"](new)
assert stats["keys"]==stats["references"]==88
assert stats["paths"]==169 and stats["joins"]==177
def starts(i):
    return Counter(u for j in tree(i) if j in cuts and j in paths for u in prefix(paths[j]))
g=prefix(paths[852])
assert len(g)==1100 and Counter(g)==starts(852)
direct=pilot["walk"](g,[])
fields="states scans full fast".split()
assert all(stats[k]==direct[k] for k in fields)
print("task 852 roots",*fields)
print(len(g),*(stats[k] for k in fields))
whole=prefix(paths[976])
assert Counter(whole)==starts(976)
print("task 976",len(whole),"roots",len(whole)-len(g),"previously excluded")
h=bits("11111110101110011010000111")
assert len(prefix(h))==8811
print("task 2565 remains with 8811 starting states")

from math import prod
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("enable assertions")

def v2(p):
    return (p & -p).bit_length()-1

def z(p):
    return Q(p,p+1)

def price(primes):
    return prod(map(z,primes))

V = {37,43,73,241,373,577,607,967,1153,1213,1291,1933,2311,3001,4027,4597,4621}
assert len(V)==17 and sum(v2(p+1) for p in V)==28
U = Q(17**4 * 19**3 * 53**3 * 79**2,2**59)
a = U/price(V)
assert a == Q(542497643326587290280279869056612458137282509,
              542941898789436872465705819216136954359840768)
d = a.denominator
b = a*(1+Q(1,2**68))
assert b == Q(160117042992577954877237774617482037492252512003126377435889035213,
              160248164061802492861513105487598581398385248409137781222993297408)
upper = a*(1+Q(1,2**500))
count = 59-5-28
assert count==26 and count+len(V)==43
assert d*(2**40)**(26-11)<=2**759
small = price([4663,5167,5323])*z(50000)**11*z(2**40)**12
assert small > upper
assert z(2**32)**13<=z(6610000000)**20
assert b*z(2**73)**20>upper
assert d*6610000000**7<=2**377
assert d*2**73*2**74*58000**5<=2**377
assert d*50000**4<=2**212
print("Small comparison margin ppm",float((small/upper-1)*10**6))
print("Seventh-prime comparison margin",float(b*z(2**73)**20/upper-1))
print("Residual denominator", d)
print("Bits at the three cutoffs",[(d*t).bit_length() for t in
    [6610000000**7,2**73*2**74*58000**5,50000**4]])
ranks=[82304,43427,22979,12196,6491,3464,1850,986,520,267,127,49,16]
def fits(h,k):
    return (5+k)**16<=2**70 and (70+16*h)*2**k<=16*1564160
for k,t in enumerate(ranks):
    assert any(fits(h+t*(26-c-k),k) for h,c in [(377,7),(212,4)])
    assert not any(fits(h+(t+1)*(26-c-k),k) for h,c in [(377,7),(212,4)])
    print(k+1,"primes at least 2^"+str(t))
