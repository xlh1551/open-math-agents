"""Check both certificate columns against the rational edge inequality."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions to check the certificate")


def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n)+1))


def v2(x):
    return (x & -x).bit_length()-1


source = Path(__file__).with_name("ChrysanthemumTable.lean").read_text()
rows = source.split("def chrData", 1)[1].split("def chrKeys", 1)[0]
data = [(int(p), int(x), int(y)) for p,x,y in
        re.findall(r"\((\d+), (\d+), (\d+)\)", rows)]
assert len(data) == len({q for q,_,_ in data}) == 65

for col,rate in enumerate((F(1), F(1251,1250)), 1):
    coeff = {row[0]: F(row[col],10**6) for row in data}
    assert sum(x != 1 for x in coeff.values()) == (65 if col == 1 else 46)
    actual = composite = excluded = 0
    for q,x in coeff.items():
        assert prime(q) and q%6 == 1 and 0 <= x <= 1
        # The worst permitted multiplier in the tail uses k=38 and
        # one factor of the rate with the parent coefficient set to 1.
        assert 38*(x+q*(rate-1)) >= 2*rate
        for k in range(2,38,6):
            if k%5 == 0 or any(k%p == 0 and p < q for p in (7,13)):
                excluded += 1
                continue
            r = q*k-1
            if not prime(r):
                composite += 1
                continue
            w = rate**v2(r+1)
            y = (r-coeff.get(r,F(1)))/(r+1)
            assert w*y*F(q,q-x) >= 1
            actual += 1
    assert actual+composite+excluded == len(data)*6
    print("weight",rate,"tail rows",len(data),"prime cases",actual,
          "composite",composite,"excluded multipliers",excluded)
