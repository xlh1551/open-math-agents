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
roots = {2264,2266,2268,2452}
assert len(new)==185 and roots <= new
refs = Counter(i for pair in list(edges.values()) + list(cuts.values()) for i in pair)
assert refs==Counter((new-roots)|{2440})
old=ph["read"](ph["sibling"]("petunia53"))
assert 2440 in old and cuts[2440]==[]
prior=prefix(paths[2440])
assert len(prior)==166
reuse=pilot["walk"](prior,[])
assert [reuse[k] for k in "states scans full fast".split()]==[541,141,26068,20993]
stats = ph["check"](new)
assert (stats["keys"],stats["paths"],stats["joins"],stats["references"])==(32,78,75,32)

start = bits("1111111010111001101000011100100")
live = bits("11111110101110011010000111001001000")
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
sides = [u for i in sorted(cuts.keys() & new) if i in paths for u in prefix(paths[i])]
uncut = [u for i in sorted(roots) for u in prefix(paths[i])]
left = prefix(live)
assert len(original)==2166
assert Counter(sides+prior)==Counter(uncut)
assert Counter(original)==Counter(uncut+left)
whole = pilot["walk"](uncut,[])
fields = "states scans full fast".split()
assert all(stats[k]+reuse[k]==whole[k] for k in fields)
print("original",len(original),"excluded",len(uncut),"new",len(sides),"prior",len(prior),"task 2263",len(left))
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
assert rows[len(live)][0]==7207
assert chosen=={37,43,73,241,373,577,607,967,1153,1213,1291,1933,2311,3001,4027,4597,4621,5323,6277}
assert (cost,upper,38-len(chosen),upper-len(chosen))==(31,42,19,23)
