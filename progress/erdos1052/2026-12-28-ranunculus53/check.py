"""Compare the cut and uncut case D computations and check the bound in case E."""
from collections import Counter
from fractions import Fraction
from math import prod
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
old = ph["read"](ph["sibling"]("pyrethrum53"))
new = ph["read"](here)
assert old == set(range(3026,3057)) and new == set(range(3057,3238))
edges, cuts, paths, prefix = (ph[k] for k in ("edges","cuts","paths","prefix"))
assert paths[3237] == tuple("true" if b=="1" else "false" for b in "1111110110101011111001")
refs = Counter(i for group in [*edges.values(),*cuts.values()] for i in group)
assert refs == Counter(range(3026,3237))
print("new tasks")
total = ph["check"](new)
print("pilot tasks")
total += ph["check"](old)
roots = prefix(paths[3237])
assert len(roots) == 4966
assert Counter(roots) == Counter(u for i in cuts if i in paths for u in prefix(paths[i]))
uncut = pilot["walk"](roots, [])
fields = "states scans full fast".split()
assert all(total[k] == uncut[k] for k in fields)
assert total["paths"] == total["joins"]+1 and total["keys"] == total["references"]
print("case D roots states scans full fast")
print(len(roots), *(total[k] for k in fields))

low,h,masks = pilot["prev"]["cases"][12]
assert not low and tuple(h) == (0,4,3,3,2)
allowed,rows=set(),[]
for p,c,C in pilot["rows"]:
    if p < 5167 and any(p not in M for M in masks) and allowed.issuperset(C):
        rows.append((p,C))
        allowed.add(p)
used,free=set(),set()
for b,(p,C) in zip("11111101101010111110000111",rows):
    if b=="1":
        masks = [M for M in masks if p not in M]
        assert masks and set(C) <= free
        free.difference_update(C)
        free.add(p)
        used.add(p)
assert used == {37,43,73,241,373,577,631,967,1153,1291,1801,1933,2311,2887,3001,4027,4597,4621}
assert len(used) == 18 and {p for p in allowed if p >= 4663} == {4663}
scale = prod(p**e for p,e in zip(pilot["S"],h,strict=True))
z = lambda p: Fraction(p,p+1)
ratio = Fraction(scale,1<<scale.bit_length()) / prod(map(z,used))
slots = 35-len(used)
R = 1<<41
assert slots == 17 and ratio.denominator * R**(slots-12) <= 1<<377
bound = z(4663) * z(5167)**3 * z(R)**13
margin = bound / (ratio*(1+Fraction(1,1<<500)))-1
assert margin > 0
print("case E",len(used),"known primes",slots,"slots if size at most 35")
print("denominator cap bits",(ratio.denominator * R**(slots-12)).bit_length())
print("strict margin in parts per million",f"{float(margin*10**6):.6f}")
