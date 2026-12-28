"""Verify the complete partition and count the exact starting states for case B."""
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
ids = ph['read'](here)
assert ids == set(range(2761,3022))
edges, cuts, paths, prefix = (ph[k] for k in ('edges','cuts','paths','prefix'))
assert paths[3021] == tuple('true' if x=='1' else 'false' for x in "111111011110")
assert len(edges) == 130 and len(cuts) == 131 and not any(cuts.values())
assert sorted(c for pair in edges.values() for c in pair) == list(range(2761,3021))
for n,(a,b) in edges.items():
    assert a < n and b < n
    assert paths[a] == paths[n]+('false',)
    assert paths[b] == paths[n]+('true',)
whole = prefix(paths[3021])
assert len(whole) == 10372
split = [leaf for n in sorted(cuts) for leaf in prefix(paths[n])]
assert Counter(whole) == Counter(split)
stats = ph['pilot']['walk'](whole, [])
print("paths joins roots states scans full fast")
print(len(cuts),len(edges),len(split),*(stats[k] for k in ('states','scans','full','fast')))

# Independently recompute the rational bounds for the two alternatives.
from fractions import Fraction as Q
from math import prod
source=dict(ph['pilot'])
source['cases']=source['prev']['cases']
b,h,M=source["cases"][12]
S=source["S"]
assert (b,tuple(h),tuple(S))==(False,(0,4,3,3,2),(11,17,19,53,79))
z=lambda p:Q(p,p+1)
price=lambda X:prod(z(p) for p in X)
value=prod(p**e for p,e in zip(S,h,strict=True))
U=Q(value,2**value.bit_length())
assert U==Q(532277709991781423,2**59)
allowed=set()
candidate=set()
for p,c,C in source["rows"]:
    if p>=3392:continue
    if all(p in A for A in M) or not allowed.issuperset(C):continue
    allowed.add(p)
    if p<1214 or not (p+1)%37 or 1627 in C:continue
    candidate.add(p)
assert candidate=={1291,1801,1933,2311,2887,3001,3343,3391}
assert allowed.difference(candidate).difference(range(1214))=={1627,3181,3253}
assert 73+1==37*2 and 1627+1==37*44 and 3181+1==37*86 and 3253+1==1627*2
assert (5+12)**16<=2**70 and (70+16*377)*2**12<=16*1564160
print('eligible extra vertices',sorted(candidate))
for flag,X,f in [('A',{37,43,73,241,373,577,607,967,1153,1213},0),
                 ('C',{37,43,73,241,373,577,631,967,1153},3)]:
    j=21+f
    t=2**22
    ratio=U/price(X)
    assert ratio.denominator*t**(j-12)<=2**377
    left=price(candidate)*z(3392)**(j-13-len(candidate))*z(t)**13
    right=ratio*(1+Q(1,2**500))
    assert left>right
    print('case',flag,'ratio',ratio,'den bits',ratio.denominator.bit_length(),
          'cap bits',(ratio.denominator*t**(j-12)).bit_length(),
          'margin ppm',f'{float((left/right-1)*1000000):.6f}',
          'outside count at least',len(X)+j+1)
