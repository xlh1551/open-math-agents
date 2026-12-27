"""Independent exact arithmetic audit of the cost-nine exclusion."""
from fractions import Fraction as F
from math import isqrt, prod
from itertools import combinations_with_replacement
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")

def prime(x):
    return x > 1 and all(x % d for d in range(2, isqrt(x)+1))

def valuation(x, p):
    assert x > 0 and p > 1
    e = 0
    while x%p == 0:
        e += 1
        x //= p
    return e

def paid_primes(t):
    # Sieve q+1 by repeated division, independently of Lean's product generation.
    labels = (11,17,19,t,79)
    result = []
    for q in range(7,32768,6):
        if not prime(q):
            continue
        u = q+1
        for p in (2,)+labels:
            while u%p == 0:
                u //= p
        if u == 1 and (q+1) & q:
            result.append(q)
    return result

free = (7,31,127,8191)
paid = {t:paid_primes(t) for t in (41,53)}
assert [len(paid[t]) for t in (41,53)] == [34,37]

src = Path(__file__).with_name("CrownvetchCotoneaster.lean").read_text()
def numbers(name):
    body = src.split("def "+name+" : List ℕ := [")[1].split("]")[0]
    return list(map(int,body.split(",")))

assert numbers("ctoFortyOne") == paid[41]
assert numbers("ctoFiftyThree") == paid[53]
assert numbers("ctoList") == sorted(set(paid[41]+paid[53]))
print("Paid primes through shift 32768 for t=41 and t=53",len(paid[41]),len(paid[53]))
assert tuple(2**e-1 for e in range(2,16) if prime(2**e-1) and (2**e-1)%6 == 1) == free
assert (2**15-1) % 7 == 0
assert F(2,2**17)/(1-F(1,4)) == F(1,49152)
assert F(49151,49152) == 1-F(1,49152)
# Cotinus coefficients in millionths.
coeff = {7:(570359,566850),31:(564484,553133),127:(4251,0),8191:(526316,0)}
R = F(13000,12999)
Y = {q:(q-F(x,10**6))/(q+1) for q,(x,y) in coeff.items()}
W = {q:(q-F(y,10**6))/(q+1)*R**valuation(q+1,2) for q,(x,y) in coeff.items()}
assert all(W[q] >= F(2001,2000)*Y[q] for q in free[:3])
assert W[8191] >= 1 and R*F(32768,32769) >= 1
for drop in (False,True):
    small = tuple(q for q in free if q != 31 or not drop)
    floor = prod(Y[q] for q in small)*F(49151,49152)
    # Each possible small prime occurs in at most one forest, or neither.
    for code in range(3**len(small)):
        P = [q for j,q in enumerate(small) if code//3**j%3 == 1]
        O = [q for j,q in enumerate(small) if code//3**j%3 == 2]
        binary = prod(Y[q] for q in P)*F(49151,49152)
        outside = prod(W[q] for q in O)
        assert binary >= floor
        if any(q != 8191 for q in O):
            assert binary*outside >= floor*F(2001,2000)
        else:
            assert outside >= 1
    print("Omit 31",drop,"assignments",3**len(small),"free floor",floor)

free_y = Y

# Listed Cotinus coefficients at the paid primes, in millionths.
coeff = {
    37:(503956,497193),
    43:(10387,3660),
    67:(31998,5487),
    151:(47233,14702),
    157:(571534,514357),
    163:(130009,87408),
    211:(511962,483807),
    241:(39635,7778),
    271:(563934,479273),
    373:(30428,0),
    577:(504112,455651),
    607:(514822,453343),
    631:(26663,0),
    967:(516448,425649),
    1087:(4000,0),
    1291:(26663,0),
    1801:(190341,0),
    2311:(882813,394537),
    2887:(32895,0),
    3001:(126525,0),
    3343:(32895,0),
    3361:(27512,0),
    3391:(525391,239173),
    3607:(522728,222556),
    4027:(502000,190246),
    4597:(9434,0),
    4663:(45455,0),
    5167:(502674,102547),
    5323:(34608,0),
    7207:(7353,0),
    10111:(28410,0),
    11551:(52632,0),
    12007:(12196,0),
    13567:(12196,0),
    13903:(52632,0),
    14431:(12659,0),
    16111:(52632,0),
    16747:(506330,0),
    17137:(526316,0),
    19843:(45455,0),
    21487:(11364,0),
    22153:(125500,0),
    22303:(12196,0),
    24547:(62500,0),
}
assert set(coeff) == set(paid[41]+paid[53])
P = 10**9
R = F(13000,12999)
Y = {q:(q-F(x,10**6))/(q+1) for q,(x,y) in coeff.items()}
W = {q:(q-F(y,10**6))/(q+1)*R**valuation(q+1,2) for q,(x,y) in coeff.items()}
B = {q:min(P,int(P*W[q])) for q in coeff}
A = {q:min(F(1),P*Y[q]/B[q]) for q in coeff}

src = Path(__file__).with_name("CrownvetchCowslip.lean").read_text()
values = src.split("def cwlData")[1].split("def cwlScale")[0]
pairs = [tuple(map(int,t)) for t in re.findall(r"\((\d+), (\d+)\)", values)]
assert len(pairs) == len(dict(pairs)) == 25
assert dict(pairs) == {q:v for q,v in B.items() if v < P}
assert F(1)-F(2,32768) >= Y[373] and R*F(32768,32769) >= 1
assert (43+1)%11 == (373+1)%11 == 0
assert valuation(44,11) == valuation(374,11) == 1
expected_base = {(41,False):885572210,(41,True):890564858,(53,False):884985935,(53,True):889879054}
for q in coeff:
    assert F(B[q],P) <= W[q] and A[q]*F(B[q],P) <= Y[q]
    if q != 43 and valuation(q+1,11) == 1:
        assert B[q] >= B[373] and Y[q] >= Y[373]
for t in (41,53):
    assert {43,373} <= set(paid[t])
    for low in (False,True):
        keys = [q for q in paid[t] if not low or (q+1)%11 or q in (43,373)]
        product = prod(F(B[q],P) for q in keys)
        base = int(product*P)
        assert base == expected_base[t,low] and str(base) in src
        for mask in range(8):
            flags = {q for j,q in enumerate((37,43,67)) if mask & (1<<j)}
            assert flags <= set(keys)
            assert F(base,P) <= prod(F(B[q],P) for q in flags)*prod(F(B[q],P) for q in set(keys)-flags)
        print("support",t,"low",low,"keys",len(keys),"base in billionths",base)


src = Path(__file__).with_name("CrownvetchCrassula.lean").read_text()
pattern = r"\| (41|53), (false|true), (\d), (\d+) => \[([^\]]*)\]"
compiled = {}
for t,a,i,s,body in re.findall(pattern,src):
    key = (int(t),a=="true",int(i),int(s))
    assert key not in compiled
    compiled[key] = [tuple(map(int,u)) for u in re.findall(r"\((\d+), (\d+)\)",body)]
assert len(compiled) == 60
default = int(P*(1-F(2,32768)))
assert default == 999938964

def price(x,h):
    # Largest integer z with (z/P)^h no greater than x.
    lo,hi = 0,P+1
    while hi-lo>1:
        z = (lo+hi)//2
        if z**h*x.denominator <= P**h*x.numerator:
            lo = z
        else:
            hi = z
    assert F(lo,P)**h <= x < F(lo+1,P)**h
    return min(lo,default)

total = 0
for t in (41,53):
    labels = (11,17,19,t,79)
    for low in (False,True):
        for variant in (0,1,2):
            entries = {s:[] for s in labels}
            used = set()
            for q in paid[t]:
                if low and (q+1)%11 == 0 and q not in (43,373):
                    continue
                if variant and q in (37,43,67):
                    continue
                witnesses = []
                for s in labels:
                    h = int(s==11) if low and q==373 else valuation(q+1,s)
                    assert h <= 3
                    witnesses.extend((s,3*q+j) for j in range(h))
                assert witnesses and used.isdisjoint(witnesses)
                used.update(witnesses)
                bound = Y[q] if variant==2 else A[q]
                v = price(bound,len(witnesses))
                if v < default:
                    for s,code in witnesses:
                        entries[s].append((code,v))
                actual = prod(F(dict(compiled[t,low,variant,s]).get(code,default),P)
                              for s,code in witnesses)
                assert actual <= bound
                total += 1
            for s in labels:
                expected = sorted(entries[s],key=lambda z:(z[1],z[0]))
                assert expected == compiled[t,low,variant,s]
                assert all(0 < v < default for _,v in expected)
                assert len(dict(expected)) == len(expected)
print("Sorted tables",len(compiled),"exceptional entries",sum(map(len,compiled.values())))
print("Terminal products checked",total,"default numerator",default)

# Evaluate the price products for the three cases for the exponent at 11.
# The full test and the flag tests use the same exact ratio correction.
def compare(t,case):
    low = case == "low"
    omit = case != "high"
    labels = (11,17,19,t,79)
    G = F(2**19-5,2**19)*F(expected_base[t,low],P)
    if omit:
        G *= F(31*61,32*62)
    floor = F(49151,49152)*prod(free_y[q] for q in free if q!=31 or not omit)
    cap = F(2,3)*(1+F(1,2**30))*(1+F(1,11**(2 if low else 6)))*(1+F(1,17**8))**4
    reserve = 15 if omit else 10
    costs = {}
    for i in range(3):
        for s in labels:
            tiers = [n for _,n in compiled[t,low,i,s]]+[default]*9
            costs[i,s] = [F(prod(tiers[:j]),P**j) for j in range(10)]

    def weight(i,h):
        return prod(costs[i,s][j] for s,j in zip(labels,h))

    total = passed = left = tested = 0
    minimum = F(1)
    for terms in combinations_with_replacement(labels,9):
        total += 1
        M = prod(terms)
        m = M.bit_length()
        ratio = F(2**(m+1),3*M)
        if ratio >= 1:
            continue
        passed += 1
        h = [terms.count(s) for s in labels]
        limit = cap*R**(m-reserve)
        first = G*floor*weight(0,h)
        assert F(2001,2000)*first > limit
        if first > limit:
            continue
        left += 1
        for mask in range(8):
            E = [q for j,q in enumerate((37,43,67)) if mask & (1<<j)]
            g = [d-sum(valuation(q+1,s) for q in E) for d,s in zip(h,labels)]
            if min(g) < 0:
                continue
            tested += 1
            joint = G*floor*prod(A[q] for q in E)*weight(1,g)
            outside = G*ratio/prod(F(B[q],P) for q in E)
            binary = floor*prod(Y[q] for q in E)*weight(2,g)
            margin = max(joint-limit, outside-limit, binary-ratio*(1+F(1,2**30)))
            assert margin > F(70,10**6)
            minimum = min(minimum,margin)
    assert (total,passed) == (715,423 if t==41 else 416)
    assert (left,tested) == {(53,"low"):(18,100),(53,"high"):(3,16)}.get((t,case),(0,0))
    print(t,case,"vectors",total,"ratio below one",passed,"retained",left,
          "flag cases",tested,"least margin in millionths",int(10**6*minimum) if tested else "-")

for t in (41,53):
    for case in ("low","middle","high"):
        compare(t,case)
