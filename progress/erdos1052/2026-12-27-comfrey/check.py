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
rate = F(6000,5999)
# Columns of ColumbineTable restricted to the small terminal candidates.
coeff = [
    (7, 570463, 562807),
    (31, 564523, 542201),
    (37, 509616, 497450),
    (43, 23827, 12067),
    (67, 32170, 8066),
    (127, 21960, 0),
    (151, 47586, 1150),
    (157, 572266, 473913),
    (163, 130682, 43536),
    (211, 511962, 464911),
    (241, 39780, 0),
    (271, 565341, 454910),
    (373, 30428, 0),
    (577, 509616, 403901),
    (607, 516448, 398900),
    (631, 26888, 0),
    (967, 517858, 338890),
    (1087, 19231, 0),
    (1291, 26928, 0),
    (1801, 190341, 0),
    (2311, 882813, 114853),
    (2887, 32895, 0),
    (3001, 129033, 0),
    (3343, 52632, 0),
    (3361, 52632, 0),
    (3391, 531250, 0),
    (3607, 526316, 0),
    (4027, 509616, 0),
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
    src = (root/"ComfreyPrices.lean").read_text()
    block = src.split("def cmz"+name+" :",1)[1].split("| _ =>",1)[0]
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
    F(6429537,8000000), F(30435477,32000000),
    F(3174451,3200000), F(2047618421,2048000000)]
src = (root/"ComfreyLists.lean").read_text()
data = literal_eval(src.split("def cmyData",1)[1].split(":=",1)[1].split("def cmyScale",1)[0].strip())
B = dict(data)
assert len(B) == len(data) == 19 and B.keys() <= paid
for q,(x,y) in C.items():
    h = ((q+1) & -(q+1)).bit_length()-1
    H = rate**h*(q-y)/(q+1)
    if q in free:
        assert Y[q] <= H
    else:
        assert min(D,(D*H).__floor__()) == B.get(q,D)

first,later,witness = map(column, ("First","Later","Witness"))
assert first.keys() == later.keys() == witness.keys() == set(S[41]+S[53])
for p,q0 in witness.items():
    assert 0 < first[p] <= later[p] <= D and later[p]*8192 <= D*8190
    assert q0 in paid and (q0+1) % p == 0
    for q in paid:
        if (q+1) % p == 0:
            assert (first[p] if q == q0 else later[p])*B.get(q,D) <= Y[q]*D**2

print("Checked 4 free shifts, 30 paid candidates, 19 rounded entries and 6 price pairs")
gaps = []
total = 0
for a in (False,True):
    d = 15 if a else 9
    skip = {241,967} if a else set()
    b0 = F(893535 if a else 889204,D)
    U = F(2,3)*(1+F(1,2**17))*(1+F(1,11**(2 if a else 4)))*(1+F(1,17**4))**4
    A = F(31*61,32*62) if a else F(1)
    G = prod(Y[q] for q in free if q != 31 or not a)*F(12287,12288)
    fixed = F(2**24-45,2**24)*A*G*b0
    for t,s in S.items():
        assert b0 <= prod(F(B.get(q,D),D) for q in Z[t]-free-skip)
        for k in (6,7):
            count = passed = 0
            for labels in combinations_with_replacement(s,k):
                M = prod(labels)
                m = M.bit_length()
                count += 1
                if 2**(m+1) >= 3*M:
                    continue
                passed += 1
                price = prod(F(first[p] if i == 0 or labels[i-1] != p else later[p],D)
                             for i,p in enumerate(labels))
                gap = fixed*price*rate**(d-m)-U
                assert gap > 0
                gaps.append((gap,a,t,labels,M,m))
            assert count == (210 if k == 6 else 330)
            total += count
            print("exponent two",a,"t",t,"K",k,"vectors",count,"past filter",passed)

gap,*row = min(gaps)
assert total == 2160 and len(gaps) == 1252
assert row == [True,41,(17,17,17,19,41,79,79),23885723707,35]
assert gap > F(1728759,10**10)
print("All 2160 cases excluded. Minimum gap on 1252 filtered rows exceeds 0.0001728759",row)
