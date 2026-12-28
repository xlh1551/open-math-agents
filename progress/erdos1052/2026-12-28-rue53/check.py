"""Cross-check the two seven-factor moves and last-integer test of Rue53.
Reconstruct all rows from the earlier pinned support catalogue.
"""
from collections import Counter
from fractions import Fraction as Q
from math import prod
from runpy import run_path
from pathlib import Path
from hashlib import sha256
import re

if not __debug__:
    raise RuntimeError("enable assertions")
here = Path(__file__).resolve().parent
script = here.parent / "2026-12-28-phlox53" / "check.py"
if not script.is_file():
    script = here.parent / "phlox53" / "check.py"
assert sha256(script.read_bytes()).hexdigest() == "72bfd092bb079bfee640253697a54da0aa089d8b092cc34724b3ed79739d1a12"
pilot = run_path(str(script))["pilot"]
src = dict(cases=pilot["prev"]["cases"],S=pilot["S"],rows=pilot["rows"])
low,h,M = src["cases"][12]
assert not low and tuple(h) == (0,4,3,3,2)
seen,rows = set(),[]
for p,c,C in src["rows"]:
    if p >= 58000:
        break
    if any(p not in mask for mask in M) and seen.issuperset(C):
        rows.append(p)
        seen.add(p)
assert rows == sorted(seen)
V = {37,43,73,241,373,577,607,967,1153,1213,1291,1933,2311,3001,4027,4597,4621}
z = lambda p: Q(p,p+1)
price = lambda W: prod(map(z,W))
U = Q(prod(p**e for p,e in zip(src["S"],h,strict=True)),2**59)
a = U / price(V)
b = a * (1+Q(1,2**68))
A,B,C,D = a.numerator,a.denominator,b.numerator,b.denominator
assert A == 542497643326587290280279869056612458137282509
assert B == 542941898789436872465705819216136954359840768
assert C == 160117042992577954877237774617482037492252512003126377435889035213
assert D == 160248164061802492861513105487598581398385248409137781222993297408
assert len(V)==17 and a*price(V)==U
assert B*(2**32)**7 <= 2**377
assert B*(2**74)**2*58000**5 <= 2**377
first = price([4663,5167,5323,5503])*z(58000)**2*z(2**32)**13
assert first > a*(1+Q(1,2**500))
assert b*z(2**74)**13 > a*(1+Q(1,2**500))
print("Six-factor lower endpoint",a)
print("Rounded upper endpoint",b)
print("Width",float(b-a),"first margin ppm",float((first/(a*(1+Q(1,2**500)))-1)*10**6))

def verify(W,total,leaves,maximal):
    counts = Counter()
    closest,largest,witness = Q(1),0,None
    def visit(i,k,x,y,taken):
        nonlocal closest,largest,witness
        counts["calls"] += 1
        r = Q(x,y)
        assert k == 6-len(taken) and 1<=k<=6
        if not W[i:] and k != 1:
            counts["empty"] += 1
            return
        assert (A*y >= B*x) == (r<=a)
        if r<=a:
            counts["under"] += 1
            return
        if k==1:
            counts["integers"] += 1
            p = a//(r-a)+1
            assert p == A*y//(B*x-A*y)+1 and r*z(p-1)<=a<r*z(p)
            assert y*(p+1)*C < x*p*D
            gap = r*z(p)/b-1
            assert gap>0
            if gap<closest:
                closest,witness = gap, taken+(p,)
            largest=max(largest,p)
            return
        p = W[i]
        assert (y*(p+1)**k*C < x*p**k*D) == (b < r*z(p)**k)
        if b < r*z(p)**k:
            counts["over"] += 1
            return
        counts["split"] += 1
        visit(i+1,k,x,y,taken)
        visit(i+1,k-1,x*p,y*(p+1),taken+(p,))
    visit(0,6,1,1,())
    assert counts["calls"]==total and counts["integers"]==leaves
    assert largest==maximal and 2*counts["split"]+1==total
    assert witness and price(witness)/b-1==closest
    print("Rows",W)
    print(dict(counts))
    print("Largest proposed integer",largest)
    print("Smallest relative margin",float(closest),"at",witness)

G = [3343]+[p for p in rows if p>=6277]
H = [p for p in rows if p>=4663]
assert len(G)==59 and len(H)==63
lean = (here/"Rue53Complete.lean").read_text()
for label,n in zip("ABCD",[A,B,C,D],strict=True):
    value, = re.findall(rf"def rsv{label} : ℕ := ([0-9]+)",lean)
    assert int(value)==n
later, = re.findall(r"def rsvTail := rsxTail \+\+\s*\[([0-9,\s]+)\]",lean)
assert list(map(int,later.split(",")))==[p for p in rows if p>=25000]
assert G[1:]==H[5:]
verify(G,5485,2105,5844130)
verify(H,14737,5504,10063180)
