"""Audit the complete group 13 tree and compare both residual states with a direct search."""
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


previous = "perilla53 petunia53 phlox53 poppy53 protea53 pyrethrum53 quince53 ranunculus53 robinia53 rosa53 rosemary53 salvia53 sanguinaria53 santolina53 saxifrage53 scabiosa53".split()
old=set()
for tag in previous:
    group=ph["read"](ph["sibling"](tag))
    assert group.isdisjoint(old)
    old.update(group)
new=ph["read"](here)
keys=ph["keys"]
ids=set(range(4027))
assert len(new)==340 and new.isdisjoint(old) and new|old==ids
assert set(keys)|set(paths)==set(cuts)|set(edges)==ids
assert not set(keys)&set(paths) and not set(cuts)&set(edges)
assert paths[4026]==() and paths[2750]==bits("111111101011")
assert paths[2084]==bits("1111111010111001101000011100100100001011000001")
assert [i for i in new if i in cuts and i in paths]==[2084]

# Every task except the root is used exactly once. Backward edges prevent cycles.
used = Counter()
for i in sorted(ids):
    if i in edges:
        a,b=edges[i]
        assert paths[a]==paths[i]+("false",)
        assert paths[b]==paths[i]+("true",)
        parents=edges[i]
    else:
        parents=cuts[i]
        assert all(j in keys for j in parents)
    assert all(j<i for j in parents)
    used.update(parents)
assert used==Counter(range(4026))
print("tree",len(ids),"keys",len(keys),"path leaves",len(cuts)-len(keys),"joins",len(edges))

def closure(i):
    yield i
    for j in edges[i] if i in edges else cuts[i]:
        yield from closure(j)
assert Counter(closure(4026))==Counter(ids)
sub=set(closure(2084))
assert sub&old=={1916}
assert (sub-{1916})==new-set(edges)
assert len(new&set(edges))==53
assert set(closure(2750))==set(range(2751))
print("task 2084",len(sub),"tasks including previous key 1916")
stats=ph["check"](new)
assert (stats["keys"],stats["paths"],stats["joins"],stats["references"])==(286,1,53,287)
prior=pilot["walk"]([keys[1916]],[])
fields="states scans full fast".split()
assert [prior[k] for k in fields]==[252,27,33334,20312]
roots=prefix(paths[2084])
assert len(roots)==2
whole=pilot["walk"](roots,[])
assert all(stats[k]+prior[k]==whole[k] for k in fields)
print("task 2084 uncut roots",*fields)
print(len(roots),*(whole[k] for k in fields))
print("Direct and split traversals agree. All 4027 task IDs accounted for.")
