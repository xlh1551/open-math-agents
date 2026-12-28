"""Reconstruct the five excluded subtrees of E and the remaining prefix."""
from fractions import Fraction
from math import prod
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

case_e = bits("11111101101010111110000111")
last = case_e + bits("00100")
fields = "states scans full fast".split()

new = ph["read"](here)
roots = {3475,3516,3818,3820,3874}
assert len(new)==334 and len(edges)==162
refs = Counter(i for kids in [*edges.values(),*cuts.values()] for i in kids)
assert refs == Counter(new-roots)
frontier = {paths[i] for i in roots} | {last}
assert len(frontier)==6
while frontier!={case_e}:
    child = max(frontier,key=len)
    parent = child[:-1]
    assert parent[:len(case_e)]==case_e and parent not in frontier
    frontier.remove(parent+("true",))
    frontier.remove(parent+("false",))
    frontier.add(parent)
stats = ph["check"](new)
assert stats["keys"]==stats["references"]==5 and stats["paths"]==167
sides = [u for i in sorted(cuts) if i in paths for u in prefix(paths[i])]
whole, left = prefix(case_e), prefix(last)
assert len(whole)==6904 and Counter(whole)==Counter(sides+left)
plain = pilot["walk"](sides,[])
assert all(stats[k]==plain[k] for k in fields)
print("case E",len(whole),"excluded",len(sides),"remaining",len(left))
print("excluded",*fields)
print(*(plain[k] for k in fields))

low,h,masks=pilot["prev"]["cases"][12]
assert not low and h==(0,4,3,3,2)
allowed,rows=set(),[]
for p,c,C in pilot["rows"]:
    if p < 6793 and any(p not in M for M in masks) and allowed.issuperset(C):
        rows.append((p,C))
        allowed.add(p)
used,free=set(),set()
for bit,(p,C) in zip(last,rows):
    if bit=="true":
        masks = [M for M in masks if p not in M]
        assert masks and set(C)<=free
        free.difference_update(C)
        free.add(p)
        used.add(p)
assert used == {37,43,73,241,373,577,631,967,1153,1291,1801,1933,2311,2887,3001,4027,4597,4621,5323}
assert {p for p,C in rows[len(last):]}=={6277,6361,6781}
assert all(p<6277 for p,C in rows[:len(last)])
scale = prod(p**e for p,e in zip(pilot["S"],h,strict=True))
z = lambda p: Fraction(p,p+1)
ratio = Fraction(scale,1<<scale.bit_length()) / prod(map(z,used))
slots = 36-len(used)
R=1<<39
assert slots==17 and ratio.denominator * R**(slots-12) <= 1<<377
bound = z(6277)*z(6361)*z(6781)*z(6793)*z(R)**13
margin = bound / (ratio*(1+Fraction(1,1<<500)))-1
assert margin > 0
print("task 3817",len(used),"known primes",slots,"slots if size at most 36")
print("denominator cap bits",(ratio.denominator * R**(slots-12)).bit_length())
print("strict margin in parts per million",f"{float(margin*10**6):.6f}")
