"""Check every small multiplier and both coefficient columns independently."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")

src = Path(__file__).with_name("CotinusTable.lean").read_text()
table = src.split("def ctiData")[1].split("def ctiKeys")[0]
rows = [tuple(map(int,t)) for t in re.findall(r"\((\d+), (\d+), (\d+)\)", table)]
def entries(name):
    return list(map(int,src.split("def "+name+" : List ℕ := [")[1].split("]")[0].split(",")))

outside,divs = entries("ctiOutside"),entries("ctiDivs")
assert len(rows) == len({q for q,_,_ in rows}) == 133
assert len(divs) == len(set(divs)) == 114
assert len(outside) == len(set(outside)) == 24

def prime(q):
    return q > 1 and all(q % j for j in range(2,isqrt(q)+1))

def v2(k):
    return (k & -k).bit_length()-1

assert all(prime(p) and p not in (2,11,17,19,41,53,79) for p in outside)
K = [k for k in range(2,500,6) if k % 5]
assert len(K) == 67
R = F(13000,12999)
assert 2*13000*(R-1) >= 2*R
assert R*F(13000,13001) >= 1
passed = composite = excluded = 0
for column,l in enumerate((F(1),R),1):
    C = {r[0]:F(r[column],10**6) for r in rows}
    for q,c in C.items():
        assert prime(q) and q % 6 == 1 and 0 <= c <= 1
        assert column == 1 or q < 13000 or c == 0
        assert 500*(c+q*(l-1)) >= 2*l
        for k in K:
            r = q*k-1
            parent = C.get(r, F(0 if column == 2 and r >= 13000 else 1))
            # Test the product before clearing its denominators.
            if l**v2(r+1) * ((r-parent)/(r+1)) * (q/(q-c)) >= 1:
                passed += 1
            elif any(1 < d < r and not r % d for d in divs):
                composite += 1
            else:
                assert any(k%p == 0 and (p <= q or p%6 != 1) for p in outside)
                excluded += 1

assert (passed,composite,excluded) == (16280,1295,247)
assert passed + composite + excluded == 2*len(rows)*len(K)
print("Edge inequalities",passed,"composite witnesses",composite,"multiplier exclusions",excluded)
pairs = {q:(F(x,10**6),F(y,10**6)) for q,x,y in rows}
for q,expected in [(7,F(6429641,8000000)),(31,F(7608879,8000000)),
                   (127,F(126995749,128000000)),(8191,F(2047618421,2048000000))]:
    a,b = pairs[q]
    Y = (q-a)/(q+1)
    weighted = R**v2(q+1)*(q-b)/(q+1)
    assert Y == expected <= weighted
    assert weighted >= (F(2001,2000)*Y if q < 8191 else 1)
    print("Free terminal",q,"binary factor",Y,"weighted comparison passed")
