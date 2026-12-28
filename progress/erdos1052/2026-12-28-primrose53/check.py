"""Rebuild the eligible rows and decode each packed bound at its own budget."""
from ast import literal_eval
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from re import findall, S
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
src = here.parent / "2026-12-28-perilla53" / "check.py"
if not src.exists():
    src = here.parent / "perilla53" / "check.py"
assert sha256(src.read_bytes()).hexdigest() == "e2e0cfccf788117c984d3241b048a90d8ffaea8da5e94bd1b0d4267cfdcc03bf"
pilot = run_path(str(src))
low,vec,masks = pilot['prev']['cases'][12]
assert not low and vec == (0,4,3,3,2) and len(masks)==21
text = (here/"Primrose53Table.lean").read_text()
rows, cells = [literal_eval(v) for v in findall(r'def prm(?:Rows|Cells) : List \S+ :=\s*(\[.*?\])\n\n',text,S)]
primes = set()
expected = []
for p,c,C in pilot['rows']:
    if p < 22000 and primes.issuperset(C) and any(p not in M for M in masks):
        primes.add(p)
        expected.append((p,c,list(C)))
assert expected == rows and len(rows)==59 and len(cells)==60
B,R,L = (pilot[name] for name in ("B","R","L"))
assert B==2**62 and R==2**28 and L==22000
scale = B * Fraction(R,R+1)**11
target = [int(scale * Fraction(L,L+1)**e) for e in range(51)]
for i in reversed(range(len(cells))):
    if i < len(rows):
        p,c,_ = rows[i]
        target = [v if e<c else min(v,int(Fraction(p,p+1)*target[e-c])) for e,v in enumerate(target)]
    z = cells[i]
    for t in target:
        z, part = divmod(z, 2**63)
        assert t == part
    assert z == 0
print(len(rows), "rows and", 51*len(cells), "bounds verified")
