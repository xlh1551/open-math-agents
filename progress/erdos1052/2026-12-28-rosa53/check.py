"""Compare the final case C decisions to the uncut search and check its full tree."""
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

old = set()
for tag in ("pyrethrum53","quince53","ranunculus53","robinia53"):
    old.update(ph["read"](ph["sibling"](tag)))
new = ph["read"](here)
assert len(new)==320 and len(old)==659
assert new.isdisjoint(old) and (new | old)==set(range(3026,4005))
assert paths[4004]==bits("111111011010")
assert paths[3877]==case_e and paths[3817]==last
refs = Counter(i for kids in [*edges.values(),*cuts.values()] for i in kids)
assert refs==Counter(range(3026,4004))
for i,(a,b) in edges.items():
    assert a<i and b<i and paths[a]==paths[i]+("false",) and paths[b]==paths[i]+("true",)
assert all(j<i and j in ph["keys"] for i,kids in cuts.items() for j in kids)

def subtree(i):
    yield i
    for j in edges[i] if i in edges else cuts[i]:
        yield from subtree(j)

assert Counter(subtree(4004))==Counter(range(3026,4005))
assert set(subtree(3817))==set(range(3517,3818))
assert new-set(subtree(3817)) <= set(edges)
stats = ph["check"](new)
assert stats["keys"]==stats["references"]==50
assert stats["paths"]==126 and stats["joins"]==144
roots = prefix(last)
assert Counter(roots)==Counter(u for i in sorted(new) if i in cuts and i in paths for u in prefix(paths[i]))
plain = pilot["walk"](roots,[])
assert all(stats[k]==plain[k] for k in fields)
print("task 3817 roots",*fields)
print(len(roots),*(plain[k] for k in fields))

# Check the complete partition against all of C, preserving any repeated states.
all_roots = prefix(paths[4004])
assert len(all_roots)==22668
leaves = sorted(set(paths) & set(cuts))
assert Counter(all_roots)==Counter(u for i in leaves for u in prefix(paths[i]))
print("case C",len(old),"prior tasks",len(new),"new tasks",len(leaves),"leaves",len(all_roots),"roots")
