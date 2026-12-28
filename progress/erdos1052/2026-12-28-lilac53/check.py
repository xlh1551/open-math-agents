# Check each coefficient comparison using fractions and trial division.
from ast import literal_eval
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import prod, isqrt
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")

root = Path(__file__).resolve().parent
rows = (root/'Lilac53Rows.lean').read_text()
data = (root/'Lilac53Data.lean').read_text()
# Copy of the primary input to eybData in the pinned EyebrightData.lean.
base = [
    (7, 570321), (13, 140641), (37, 503911), (43, 7821), (67, 31282), (73, 7821),
    (103, 125125), (127, 1203), (151, 46891), (157, 571414), (211, 505862), (241, 33463),
    (271, 562563), (313, 142827), (373, 20796), (421, 11723), (541, 125125), (577, 503911),
    (607, 500500), (631, 10568), (823, 1000), (967, 500500), (1087, 1000), (1153, 7821),
    (1213, 1000), (1291, 7844), (1801, 188477), (1933, 1000), (2143, 1000), (2311, 880982),
    (2503, 142609), (2887, 31282), (3001, 125125), (3343, 1000), (3391, 525391), (4027, 500500),
    (4327, 1000), (4597, 1000), (4621, 761963), (4663, 7821), (4831, 500500), (5167, 500500),
    (5323, 1000), (5503, 1000), (5737, 1000), (6277, 503968), (6781, 50782), (6793, 1000),
    (7207, 1000), (8053, 1000), (8191, 500500), (9157, 500500), (9241, 523926), (9343, 1000),
    (9661, 1000), (10111, 1000), (10333, 1000), (11551, 1000), (12007, 1000), (12553, 7935),
    (13567, 1000), (13903, 1000), (14173, 144532), (14407, 507813), (16111, 1000), (16381, 1000),
    (16411, 15625), (16747, 500500), (18313, 1000), (18481, 47852), (18523, 15625), (20023, 140870),
    (21487, 1000), (22153, 125125), (23977, 1000), (24007, 1000), (24547, 31739), (27763, 1000),
    (28627, 1000), (28813, 15625), (32911, 187563), (33493, 1000), (34543, 156250), (46093, 125125),
    (49057, 1000), (49927, 39063), (53503, 125125), (53887, 500500), (57037, 500500), (73453, 125125),
    (74623, 156250), (76471, 562563), (78607, 1000), (80263, 1000), (92383, 1000), (102607, 500500),
    (107773, 1000), (113383, 156250), (114073, 1000), (115327, 507813), (117127, 1000), (131071, 62500),
    (136951, 531250), (142357, 3907), (147583, 1000), (152941, 125125), (160183, 126954), (165247, 3907),
    (177223, 1000), (184831, 531250), (203977, 62500), (205213, 1000), (208657, 1000), (216991, 625000),
    (230653, 15625), (237157, 1000), (241603, 125125), (245071, 62500), (257791, 15625), (263287, 500500),
    (273901, 62500), (276343, 250000), (279751, 3907), (305413, 1000), (318211, 625000), (354463, 1000),
    (368743, 1000), (369661, 62500), (392767, 1000), (408271, 250000), (428023, 1000), (432343, 1000),
    (433981, 250000), (487387, 500500), (494383, 1000), (524287, 500500), (526573, 1000), (561373, 1000),
    (569431, 3907), (587623, 1000), (591391, 531250), (596863, 1000), (596983, 250000), (636421, 250000),
    (650011, 500500), (702847, 507813), (730591, 531250), (739327, 1000), (785503, 15625), (867577, 62500),
    (907063, 250000), (974773, 1000), (995587, 1000), (1048573, 1000), (1182781, 62500), (1223527, 1000),
    (1281463, 15625), (1300021, 1000), (1405693, 15625), (1461181, 62500), (1597663, 250000), (1606783, 15625),
    (1932823, 1000)]
extra = literal_eval(data.split('eybData .primary ++')[1].split('def llbKeys')[0].strip())
C = dict(base + extra)
assert len(C) == len(base) + len(extra) == 168 and len(base) == 163
B = 10**6
premium = {int(s):int(a) for s,a in re.findall(r'if s = (\d+) then (\d+)', rows)}
assert premium == {11:28,17:25,19:25,53:3,79:3}
def prime(n):
    return n > 1 and all(n%j for j in range(2,isqrt(n)+1))
def smooth(n):
    for p in (2,*premium):
        while n%p == 0:
            n //= p
    return n == 1
def y(p):
    return F(B*p-C.get(p,B), B*(p+1))
def ret(p):
    return F(B*p-C[p], B*p)
multipliers = [k for k in range(2,2000,6) if smooth(k)]
assert len(multipliers)==28
assert multipliers == [x for v in re.findall(r'∀ k ∈ (\[[0-9,]+\]), llpRow k',rows) for x in literal_eval(v)]
divs = literal_eval(rows.split('def llpDivs : List ℕ :=')[1].split('abbrev llpRow')[0].strip())
checks = Counter()
hits = 0
for q,c in sorted(C.items()):
    assert prime(q) and q%6==1 and 1000<=c<=B
    for k in multipliers:
        r = q*k-1
        # Only one premium is used for each label dividing k.
        a = prod(F(B+t,B) for s,t in premium.items() if k%s==0)
        if ret(q) <= a*F(r-1,r+1):
            checks["default"] += 1
        elif any(1 < d < r and r%d == 0 for d in divs):
            checks["divisor"] += 1
        else:
            assert ret(q) <= a*y(r)
            checks["table"] += 1
        if prime(r):
            hits += 1
            assert ret(q) <= a*y(r)
assert hits == 801 and sum(checks.values()) == 4704
small = sorted(q for q in C if q<1000)
pairs = 0
for p,q in combinations(small,2):
    a = ret(p)*ret(q)
    if (p,q)==(43,73):
        assert a <= min(y(6277),1-F(1,2*p*q))
    else:
        assert a <= 1-F(1,p*q)
    pairs += 1
assert len(small)==25 and pairs==300
print(len(C),"keys,",len(multipliers),"multipliers,",hits,"prime parents,",pairs,"pairs")
print("Single child tests",sorted(checks.items()))
