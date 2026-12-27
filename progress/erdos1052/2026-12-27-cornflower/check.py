"""Reconstruct the terminal lists and test all unordered multisets exactly."""
from ast import literal_eval
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import isqrt, prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run without -O")

root = Path(__file__).resolve().parent
D = 10**6
rate = F(8192,8191)
# Columns of CorianderTable restricted to the small terminal candidates.
coeff = [
    (7, 570420, 564816),
    (31, 564523, 547634),
    (37, 506010, 495544),
    (43, 12999, 1601),
    (67, 32170, 0),
    (127, 9160, 0),
    (151, 47586, 7885),
    (157, 572266, 486092),
    (163, 130682, 65339),
    (211, 511962, 474302),
    (241, 39635, 0),
    (271, 565341, 466976),
    (373, 30428, 0),
    (577, 509083, 429618),
    (607, 516448, 425956),
    (631, 26888, 0),
    (967, 517858, 382005),
    (1087, 11442, 0),
    (1291, 26770, 0),
    (1801, 190341, 0),
    (2311, 882813, 217923),
    (2887, 32895, 0),
    (3001, 127718, 0),
    (3343, 52632, 0),
    (3361, 52632, 0),
    (3391, 531250, 86071),
    (3607, 526316, 59700),
    (4027, 507463, 8424),
    (4597, 21740, 0),
    (4663, 45455, 0),
    (5167, 517858, 0),
    (5323, 45455, 0),
    (7207, 35715, 0),
    (8191, 526316, 0),
]
C = {q:(F(x,D), F(y,D)) for q,x,y in coeff}
Y = {q:(q-x)/(q+1) for q,(x,y) in C.items()}


def candidates(labels):
    for q in range(7,8192,6):
        if any(q % p == 0 for p in range(2,isqrt(q)+1)):
            continue
        k = q+1
        for p in (2,)+labels:
            while k % p == 0:
                k //= p
        if k == 1:
            yield q


def column(name):
    src = (root/"CornflowerPrices.lean").read_text()
    block = src.split("def cfz"+name+" :",1)[1].split("| _ =>",1)[0]
    rows = re.findall(r"\| (\d+) => (\d+)(?:/1000000)?\n",block)
    assert len(rows) == 6
    return {int(p):int(x) for p,x in rows}


S = {t:(11,17,19,t,79) for t in (41,53)}
Z = {t:set(candidates(s)) for t,s in S.items()}
free = {7,31,127,8191}
assert all({q for q in z if q & (q+1) == 0} == free for z in Z.values())
paid = (Z[41] | Z[53])-free
assert paid | free == C.keys() and len(paid) == 30
assert [len(Z[t]-free) for t in (41,53)] == [24,27]
assert [Y[q] for q in sorted(free)] == [
    F(321479,400000), F(30435477,32000000),
    F(3174771,3200000), F(2047618421,2048000000)]
src = (root/"CornflowerLists.lean").read_text()
data = literal_eval(src.split("def cfyData",1)[1].split(":=",1)[1].split("def cfyScale",1)[0].strip())
B = dict(data)
assert len(B) == len(data) == 22 and B.keys() <= paid
for q,(x,y) in C.items():
    h = ((q+1) & -(q+1)).bit_length()-1
    H = rate**h*(q-y)/(q+1)
    if q in free:
        assert Y[q] <= H
    else:
        assert min(D,(D*H).__floor__()) == B.get(q,D)

later = column("Later")
tiers = {}
block = (root/"CornflowerPrices.lean").read_text().split("def cfzTiers",1)[1].split("| _ =>",1)[0]
for p,entries in re.findall(r"\| (\d+) => \[([^\]]+)\]",block):
    tiers[int(p)] = [(int(q),int(v)) for q,v in re.findall(r"\((\d+), (\d+)/1000000\)",entries)]
assert later.keys() == tiers.keys() == set(S[41]+S[53])
schedule = {}
for p,row in tiers.items():
    assert len(row) == {17:3,79:2}.get(p,1) and len(dict(row)) == len(row)
    assert all(q in paid and (q+1) % p == 0 for q,_ in row)
    amounts = [v for _,v in row]+[later[p]]
    assert 0 < amounts[0] and amounts == sorted(amounts) and amounts[-1]*8192 <= D*8190
    for q in paid:
        if (q+1) % p == 0:
            assert dict(row).get(q,later[p])*B.get(q,D) <= Y[q]*D**2
    schedule[p] = amounts+[later[p]]*(8-len(amounts))
    print("label",p,"successive prices in millionths",amounts)

print("Checked 4 free shifts, 30 paid candidates, 22 rounded entries and 6 price schedules")
gaps = []
total = 0
for a in (False,True):
    d = 15 if a else 9
    skip = {241,967} if a else set()
    U = F(2,3)*(1+F(1,2**17))*(1+F(1,11**(2 if a else 4)))*(1+F(1,17**4))**4
    A = F(31*61,32*62) if a else F(1)
    G = prod(Y[q] for q in free if q != 31 or not a)*F(12287,12288)
    for t,s in S.items():
        base = prod(F(B.get(q,D),D) for q in Z[t]-free-skip)
        b0 = int(base*D)
        assert b0 == {(41,True):892770, (53,True):892123,
                      (41,False):888245, (53,False):887601}[t,a]
        fixed = F(2**21-51,2**21)*A*G*F(b0,D)
        k = 8
        count = passed = 0
        for labels in combinations_with_replacement(s,k):
            M = prod(labels)
            m = M.bit_length()
            count += 1
            if 2**(m+1) >= 3*M:
                continue
            passed += 1
            price = prod(F(v,D) for p in s for v in schedule[p][:labels.count(p)])
            gap = fixed*price*rate**(d-m)-U
            assert gap > 0
            gaps.append((gap,a,t,labels,M,m))
        assert count == 495 and passed == (296 if t == 41 else 292)
        total += count
        print("exponent two",a,"t",t,"K",k,"vectors",count,"past filter",passed)

gap,*row = min(gaps)
assert total == 1980 and len(gaps) == 1176
assert row == [True,53,(17,17,17,17,19,19,79,79),188172896521,38]
assert gap > F(1830,10**8)
print("All 1980 cases excluded. Minimum gap on 1176 filtered rows exceeds 0.00001830",row)
