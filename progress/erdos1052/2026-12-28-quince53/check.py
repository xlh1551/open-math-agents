"""Independently partition the 22,668 case C roots and recover the two surviving prefixes."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from re import findall

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
src = here.parent / "2026-12-28-phlox53" / "check.py"
if not src.exists():
    src = here.parent / "phlox53" / "check.py"
assert sha256(src.read_bytes()).hexdigest() == "72bfd092bb079bfee640253697a54da0aa089d8b092cc34724b3ed79739d1a12"
ph = run_path(str(src))
ids = ph['read'](here)
edges, cuts, paths, prefix = (ph[k] for k in ('edges','cuts','paths','prefix'))
assert len(ids)==113 and len(edges)==50 and len(cuts)==63 and not any(cuts.values())
roots = {3878,3896,3906,3908,3911,3913,3915,3993,3995,3997,3999,4001,4003}
assert sorted(i for pair in edges.values() for i in pair)==sorted(ids-roots)
def bits(s):
    return tuple("true" if c=="1" else "false" for c in s)
case = bits("111111011010")
left = bits("1111110110101011111001")
right = bits("11111101101010111110000111")
front = {paths[n] for n in roots} | {left,right}
assert len(front)==15
while front!={case}:
    leaf = max(front,key=len)
    p = leaf[:-1]
    assert leaf[:len(case)] == case and len(p)>=len(case) and p not in front
    front.remove(p+("true",))
    front.remove(p+("false",))
    front.add(p)
sides = [u for i in sorted(cuts) for u in prefix(paths[i])]
whole = prefix(case)
assert len(whole)==22668 and len(sides)==10798
assert Counter(whole)==Counter(sides+prefix(left)+prefix(right))
print("case C",len(whole),"excluded",len(sides))
p = ph["pilot"]
masks = p['prev']['cases'][12][2]
allowed,rows=set(),[]
for q,c,C in p['rows']:
    if q < 22000 and any(q not in m for m in masks) and allowed.issuperset(C):
        allowed.add(q)
        rows.append((q,C))
shared={37,43,73,241,373,577,631,967,1153,1291,1801,1933,2311,2887,3001}
for i,word,hi,added in [(3237,left,3391,{3343}),(3877,right,4663,{4027,4597,4621})]:
    used, free = set(),set()
    for bit,(q,C) in zip(word,rows):
        if bit=='true':
            assert free.issuperset(C)
            free.difference_update(C)
            free.add(q)
            used.add(q)
    assert used == shared | added
    assert all(q<hi for q in used) and all(q>=hi for q,C in rows[len(word):])
    tag = "D" if i==3237 else "E"
    final = (here/"Quince53Complete.lean").read_text()
    raw, = findall(r'def qnc'+tag+r' := \[([a-z,]+)\]',final)
    assert tuple(reversed(raw.split(','))) == word
    ns, = findall(r'def qncSet'+tag+r' : Finset ℕ :=\s*\{([0-9,]+)\}',final)
    assert list(map(int,ns.split(','))) == sorted(used)
    live=sum(used.isdisjoint(m) for m in masks)
    assert live
    print(i,len(prefix(word)),"roots",live,"masks",sorted(used))
stats = ph['check'](ids)
assert stats['roots']==len(sides)
