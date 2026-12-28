"""Independently check the split in A and the count bound for both prefixes."""
from fractions import Fraction
from math import prod
from re import findall, MULTILINE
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
roots = {853,855,858,873,929,973,975,2568,2624,2652,2654,2657,2659,
         2677,2679,2681,2683,2685,2687,2749}
assert len(new)==286 and len(cuts)==153 and len(edges)==133 and not any(cuts.values())
refs = Counter(i for pair in edges.values() for i in pair)
assert refs==Counter(new-roots) and roots <= new
stats = ph["check"](new)
assert stats["paths"]==153 and stats["keys"]==0
case = bits("111111101011")
survivors = {852:bits("1111111010111001101001011100000"),
             2565:bits("11111110101110011010000111")}
prior = {}
for file,i in [("Phlox53Pilot",38),("Poppy53Complete",427)]:
    src = ph["sibling"](file.split("53")[0].lower()+"53") / (file+".lean")
    raw, = findall(rf"^theorem psf13_t{i:05} : pnxPiece false \(ppvVector false\) \(ppvMasks false\) \[([a-z,]+)\] = true :=",
                   src.read_text(),flags=MULTILINE)
    prior[i] = tuple(reversed(raw.split(",")))
front = {paths[i] for i in roots} | set(prior.values()) | set(survivors.values())
assert len(front)==24
while front != {case}:
    leaf = max(front,key=len)
    parent = leaf[:-1]
    assert parent[:len(case)]==case and parent not in front
    front.remove(parent+("false",))
    front.remove(parent+("true",))
    front.add(parent)
all_a = prefix(case)
old = [u for path in prior.values() for u in prefix(path)]
sides = [u for i in sorted(cuts) for u in prefix(paths[i])]
left = {i:prefix(path) for i,path in survivors.items()}
assert Counter(all_a)==Counter(old+sides+left[852]+left[2565])
uncut = pilot["walk"](sides,[])
fields = "states scans full fast".split()
assert all(stats[k]==uncut[k] for k in fields)
print("case A",len(all_a),"prior",len(old),"new",len(sides))
print("remaining roots",*(f"{i}={len(group)}" for i,group in left.items()))

low,h,masks = pilot["prev"]["cases"][12]
assert not low and tuple(h)==(0,4,3,3,2)
allowed,rows=set(),[]
for p,c,C in pilot["rows"]:
    if p < 6300 and any(p not in M for M in masks) and allowed.issuperset(C):
        rows.append((p,C))
        allowed.add(p)
used = {}
for i,word in survivors.items():
    free,chosen=set(),set()
    for bit,(p,C) in zip(word,rows):
        if bit=="true":
            assert set(C)<=free
            free.difference_update(C)
            free.add(p)
            chosen.add(p)
    used[i]=chosen
common = used[852] & used[2565]
assert used[852]-common == {3343} and used[2565]==common
assert common=={37,43,73,241,373,577,607,967,1153,1213,1291,1933,2311,3001,4027,4597,4621}
live = [M for M in masks if common.isdisjoint(M)]
assert len(live)==1
scale = prod(p**e for p,e in zip(pilot["S"],h,strict=True))
assert prod(p+1 for p in live[0])==scale*(1<<scale.bit_length())
z = lambda p: Fraction(p,p+1)
ratio = Fraction(scale,1<<scale.bit_length()) / prod(map(z,common))
slots = 34-len(common)
R = 1<<45
cap = ratio.denominator * R**(slots-12)
assert slots==17 and cap <= 1<<377
print("common",sorted(common))
print("compatible mask",sorted(live[0]))
print("denominator cap bits",cap.bit_length())
bound = prod(map(z,[4663,5167,5323,5503]))
for i,L,F,f in [(852,6277,{3343},3),(2565,5503,{4663,5167,5323},1)]:
    remaining = rows[len(survivors[i]):]
    assert remaining[0][0]==(6277 if i==852 else 4663)
    assert F==(used[i]-common) | {p for p,C in remaining if p<L}
    assert len(F)+f==slots-13 and max(F)<L
    price = prod(map(z,F))*z(L)**f
    assert price>=bound
    margin = price*z(R)**13/(ratio*(1+Fraction(1,1<<500)))-1
    assert margin>0
    print(i,"strict margin in parts per million",f"{float(margin*10**6):.6f}")

# Compare the required interval to the rounded one in rsxScan.
R = 1<<38
assert ratio.denominator * R**6 <= 1<<377
top = ratio*(1+Fraction(1,1<<500))/z(R)**13
lo,hi = Fraction(9991817624,10**10),Fraction(9991817625,10**10)
assert lo < ratio < top < hi
print("required width",f"{float(top-ratio):.10g}","rounded width",float(hi-lo))
allowed=set()
for p,c,C in pilot["rows"]:
    if p<25000 and any(p not in M for M in masks) and allowed.issuperset(C):
        allowed.add(p)
source = (here/"Rosemary53Complete.lean").read_text()
for tag,expected in [("rsmMask",live[0]),("rsmSet",common)]:
    nums, = findall(rf"def {tag} : Finset ℕ :=\s*\{{([0-9,]+)\}}",source)
    assert list(map(int,nums.split(","))) == sorted(expected)
for tag,i in [("rsmG",852),("rsmH",2565)]:
    raw, = findall(rf"def {tag} := \[([a-z,\s]+)\]",source)
    assert tuple(reversed(raw.replace(" ","").replace("\n","").split(","))) == survivors[i]
source = (here/"Rosemary53ThirtySix.lean").read_text()
tail, = findall(r"def rsxTail : List ℕ :=\s*\[([0-9,\s]+)\]",source)
assert list(map(int,tail.split(","))) == sorted(p for p in allowed if p>=6277)
assert sorted(p for p in allowed if 4663<=p<6277)==[4663,5167,5323,5503,5623]
for i,limit,expected in [(852,6277,627),(2565,4663,1845)]:
    W = sorted((used[i]-common) | {p for p in allowed if p>=limit})
    counts = Counter()
    def visit(offset,remaining,x):
        p = W[offset] if offset<len(W) else 25000
        if x < lo:
            counts["under"]+=1
        elif x*z(p)**remaining > hi:
            counts["over"]+=1
        else:
            assert offset<len(W) and remaining>0
            counts["split"]+=1
            visit(offset+1,remaining,x)
            visit(offset+1,remaining-1,x*z(p))
    visit(0,5,Fraction(1))
    assert sum(counts.values())==expected and counts["split"]*2+1==expected
    print(i,len(W),"candidates",expected,"visits",dict(counts))
