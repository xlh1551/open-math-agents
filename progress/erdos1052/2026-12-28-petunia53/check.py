"""Check three disjoint computational obligations in the high search."""
from ast import literal_eval
from collections import Counter
from hashlib import sha256
from pathlib import Path
from re import findall
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
src = here.parent / "2026-12-28-perilla53" / "check.py"
if not src.exists():
    src = here.parent / "perilla53" / "check.py"
assert sha256(src.read_bytes()).hexdigest() == "e2e0cfccf788117c984d3241b048a90d8ffaea8da5e94bd1b0d4267cfdcc03bf"
pilot = run_path(str(src))
keys, walk = pilot['keys'], pilot['walk']
source = '\n'.join((here/('Petunia53'+m+'.lean')).read_text() for m in ('Large','First','Second','Complete'))
for number,data in findall(r'def psf13_k(\d+) : PnxKey :=\s*(\([^\n]+\))',source):
    n=int(number)
    f,l,j,u,v,J=literal_eval(data)
    assert n not in keys and J==sorted(set(J),reverse=True)
    keys[n]=(f,l,j,u,v,tuple(J))
assert set(keys)==set(range(296,342))|{39,40,41,1916}
bits, = findall(r'psf13_t02440 : pnxPiece false \(ppvVector false\) \(ppvMasks false\) \[([a-z,]+)\]',source)
pilot['path'][:]=reversed(bits.split(','))
assert len(pilot['path'])==39 and set(pilot['path'])=={'true','false'}
leaves = pilot['prefix']()
assert leaves
refs={}
for n,body in findall(r'theorem psf13_t(\d+) : [^\n]+\n  by\n    apply ([^\n]+)\n    decide \+kernel',source):
    n=int(n)
    assert n not in refs
    refs[n]=list(map(int,findall(r'pnx_cons psf13_t(\d+)',body)))
    assert all(i<n for i in refs[n])
assert set(refs)==set(range(296,342))|{1916,2440}
assert not refs[1916] and not refs[2440] and len(refs[341])==42
assert sorted(i for r in refs.values() for i in r)==list(range(296,341))

print("task roots states scans products residue_products")
total=Counter()
for n in (1916,2440,341):
    roots=leaves if n==2440 else [keys[n]]
    part=walk(roots,[])
    if n==341:
        # Check each reused key with the whole list of cuts active at its use site.
        combined=sum((walk([keys[i]],refs[i]) for i in range(296,342)),Counter())
        assert part==combined
    total+=part
    print(n,len(roots),*(part[k] for k in ('states','scans','full','fast')))
print("sum",2+len(leaves),*(total[k] for k in ('states','scans','full','fast')))
