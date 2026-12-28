"""Check the partition of H, the two surviving prefixes, and their shift costs."""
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
roots = {985,1284,1286,1518,1623,2454,2456,2562}
assert len(new)==452 and roots <= new
refs = Counter(i for pair in list(edges.values()) + list(cuts.values()) for i in pair)
assert refs==Counter(new-roots)
stats = ph["check"](new)
assert (stats["keys"], stats["paths"], stats["joins"], stats["references"]) == (26,217,209,26)

# Both paths take 5323 and differ only in their choice at 4663.
h = bits("11111110101110011010000111")
live = {1283: h+bits("10100"), 2453: h+bits("00100")}
front = {paths[i] for i in roots} | set(live.values())
assert len(front)==10
while front!={h}:
    word = max(front,key=len)
    x = word[:-1]
    assert x[:len(h)]==h and x not in front
    front.remove(x+("true",))
    front.remove(x+("false",))
    front.add(x)
all_h = prefix(h)
sides = [u for i in sorted(cuts) if i in paths for u in prefix(paths[i])]
uncut = [u for i in sorted(roots) for u in prefix(paths[i])]
left = {i:prefix(word) for i,word in live.items()}
assert (len(uncut),len(left[1283]),len(left[2453]))==(6008,637,2166)
assert Counter(sides)==Counter(uncut)
assert len(all_h)==8811 and Counter(all_h)==Counter(uncut+left[1283]+left[2453])
whole = pilot["walk"](uncut,[])
fields = "states scans full fast".split()
assert all(stats[k]==whole[k] for k in fields)
print("H",len(all_h),"new",len(uncut),"1283",len(left[1283]),"2453",len(left[2453]))
print("uncut",*fields)
print(*(whole[k] for k in fields))

low,v,masks = pilot["prev"]["cases"][12]
assert not low and tuple(v)==(0,4,3,3,2)
allowed,rows=set(),[]
for p,c,C in pilot["rows"]:
    if p<=6277 and any(p not in M for M in masks) and allowed.issuperset(C):
        rows.append((p,C))
        allowed.add(p)
assert [p for p,C in rows[len(h):]]==[4663,5167,5323,5503,5623,6277]
fixed={37,43,73,241,373,577,607,967,1153,1213,1291,1933,2311,3001,4027,4597,4621}
for i,word in live.items():
    free,chosen=set(),set()
    for bit,(p,C) in zip(word,rows[:-1],strict=True):
        if bit=="true":
            assert set(C)<=free
            free.difference_update(C)
            free.add(p)
            chosen.add(p)
    assert chosen==fixed|({4663,5323} if i==1283 else {5323})
    assert sum(chosen.isdisjoint(M) for M in masks)==1
    cost=sum(((p+1)&-(p+1)).bit_length()-1 for p in chosen)
    upper=len(chosen)+59-5-cost
    assert (cost,upper,37-len(chosen),upper-len(chosen))==(
        (33,40,18,21) if i==1283 else (30,42,19,24))
    print(i,"prefix",sorted(chosen),"cost",cost,"upper",upper)
