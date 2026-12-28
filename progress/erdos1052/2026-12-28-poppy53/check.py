"""Recompute task 427 with and without earlier exact continuation cuts."""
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
read, folder = ph['read'], ph['sibling']
old = read(folder("perilla53")) | read(folder("petunia53"))
assert old == {39,40,41,139,1916,2440,*range(296,342)}
ids = read(here)
assert ids == set(range(39,428))-old
edges, cuts, paths = ph['edges'], ph['cuts'], ph['paths']
def tree(n):
    yield n
    for child in edges[n] if n in edges else cuts[n]:
        yield from tree(child)
members = list(tree(427))
assert sorted(members) == list(range(39,428))
assert set(tree(148)) == set(range(39,149))
assert set(tree(422)) == set(range(149,423))
assert 341 in cuts[342] and len(cuts[341]) == 42
print("new")
stats = ph['check'](ids)
print("including earlier dependencies")
total = ph['check'](old & set(members)) + stats
print("uncut prefix roots states scans full fast")
roots = ph['prefix'](paths[427])
whole = ph['pilot']['walk'](roots, [])
fields = "states scans full fast".split()
assert all(total[k] == whole[k] for k in fields)
assert total['keys'] == total['references']
assert total['paths'] == total['joins']+1
print("".join('1' if b=='true' else '0' for b in paths[427]),len(roots),*(whole[k] for k in fields))
