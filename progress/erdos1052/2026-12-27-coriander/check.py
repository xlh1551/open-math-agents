"""Exact checks of the rate-one and outside-rate edge coefficients."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")

source = Path(__file__).with_name("CorianderTable.lean").read_text()
rows = [(int(p),int(x),int(y)) for p,x,y in re.findall(
    r"\((\d+), (\d+), (\d+)\)", source.split("def cdrData")[1].split("def cdrKeys")[0])]
divs = list(map(int,source.split("def cdrDivs : List ℕ := [")[1].split("]")[0].split(",")))
assert len(rows) == len({q for q,_,_ in rows}) == 107
assert len(divs) == len(set(divs)) == 70


def prime(q):
    return q > 1 and all(q % j for j in range(2,isqrt(q)+1))


def v2(k):
    return (k & -k).bit_length()-1


D = 10**6
R = F(8192,8191)
assert 2*8192*(R-1) >= 2*R
assert R*F(8192,8193) >= 1
fast = 0
for column,l in enumerate((F(1),R),1):
    C = {row[0]:F(row[column],D) for row in rows}
    excluded = composite = actual = prime_edges = 0
    for q,c in C.items():
        assert prime(q) and q % 6 == 1 and 0 <= c <= 1
        assert column == 1 or q < 8192 or c == 0
        assert 302*(c+q*(l-1)) >= 2*l
        for k in range(2,302,6):
            if k % 5 == 0:
                continue
            u = l**v2(k)
            fast += int(2*u <= k*(c+q*(u-1)))
            if (k==14 and q>7) or (k==26 and q>13) or any(
                    k==2*p and q>=p for p in (31,37,43)):
                excluded += 1
                continue
            r = q*k-1
            if any(1 < d < r and r % d == 0 for d in divs):
                composite += 1
                continue
            actual += 1
            prime_edges += int(prime(r))
            parent = C.get(r, F(0 if column == 2 and r >= 8192 else 1))
            assert l**v2(k) * ((r-parent)/(r+1)) * (q/(q-c)) >= 1
    assert (excluded,composite,actual,prime_edges) == (523,2716,1041,850)
    print("rate",l,"keys",len(C),"multiplier exclusions",excluded,
          "composite witnesses",composite,"edge inequalities",actual,"prime parents",prime_edges)

assert fast == 7700
print("Parent coefficient one suffices for",fast,"of",2*len(rows)*40,"tests")
expected = [F(321479,400000),F(30435477,32000000),F(3174771,3200000),F(2047618421,2048000000)]
pairs = {q:(F(x,D),F(y,D)) for q,x,y in rows}
for q,value in zip((7,31,127,8191), expected):
    a,b = pairs[q]
    assert (q-a)/(q+1) == value <= R**v2(q+1)*(q-b)/(q+1)
print("Four free terminal comparisons checked")
