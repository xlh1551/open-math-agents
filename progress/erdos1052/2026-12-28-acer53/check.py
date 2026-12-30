"""Independent arithmetic audit of the index-sixty bound on ordinary outside roots."""
from ast import literal_eval
from fractions import Fraction as Q
from hashlib import sha256
from collections import Counter
from math import prod
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
root = Path(sys.argv[1]) if len(sys.argv)>1 else here.parent

def read(package, file, digest):
    for d in [root/package, *sorted(root.glob("20??-??-??-"+package), reverse=True)]:
        if (d/file).is_file():
            data = (d/file).read_bytes()
            assert sha256(data).hexdigest() == digest
            return data.decode()
    raise FileNotFoundError(file)

sources = {suffix: (here / ("Acer53" + suffix + ".lean")).read_text()
           for suffix in ("Balance", "Residue", "Split", "Complete")}
for suffix, text in sources.items():
    names = re.findall(r"^theorem (\w+)", text, re.M)
    assert names and names == re.findall(r"^#print axioms (\w+)", text, re.M)
assert "def acrM : ℕ := chvProduct 53 tmxH50.1" in sources["Balance"]
decl = " ".join(sources["Split"].split("def acrFinish", 1)[1].split("theorem", 1)[0].split())
assert decl == (": NglFinish := fun j x y _ => decide "
                "(j ≤ 23 ∧ 2^32 ∣ y ∧ ¬Nat.ModEq 24 (acrM*(y/2^32)) (2*x) ∧ "
                "(j ≤ 22 ∨ ¬Nat.ModEq 3 (acrM*y*2^28) (2^60*x)))")
assert "zzpRoot acrFinish (21+1) (2^24) = true" in sources["Complete"]
assert "filter (yrrRoot n S)).card ≤ 21" in sources["Complete"]
assert "divMaxPow 2).divisors.card) ≤ 21" in sources["Complete"]

k, R = 21, 2**24

thymus = read("thymus53","Thymus53Rows.lean",
    "0ec4e7d7afdb41f5c1deaf48def0d078acb6210c55a7aa2e1de7250a59cc47e9")
trifolium = read("trifolium53","Trifolium53Rows.lean",
    "eaf7ca78e25114df5b213662f883ac1744ff41d2a64195b512857bc1568d6c2d")
charges, [mask] = literal_eval(thymus.split("def tmxH50 : SliEntry := ")[1].splitlines()[0])
mandatory = literal_eval(trifolium.split("def trfKeys : List ℕ := ")[1].splitlines()[0])
optional = sorted(literal_eval(trifolium.split("def trfNext : Finset ℕ := ")[1].splitlines()[0]))
assert charges == (1,6,2,3,1)
assert len(set(mandatory)) == 10 and len(optional) == 13
assert max(mandatory)<2887<=min(optional) and max(optional)<9600
assert not set(mask).intersection(mandatory+optional)

def cost(p):
    n, c = p+1, 0
    while n%2 == 0:
        n //= 2
        c += 1
    return c

def z(q):
    return Q(q,q+1)

def ratio(X):
    return prod((z(p) for p in X),start=Q(1))

M = prod(p**a for p,a in zip((11,17,19,53,79),charges,strict=True))
assert M.bit_length() == 60 and M%3 == 1
target = Q(M,2**60)
budget = 60-5-sum(map(cost,mandatory))
assert budget == 38 and max(mandatory)<R
print("Budget",budget,"reserve",k+1,"radius",R)
L = 58000
tilia = read("tilia53","Tilia53Rows.lean",
    "2452d079cdfe56c76987ebfdded8123d4b492d0c40dbe3c1efc379f92e1da514")
myrtle = read("myrtle53","Myrtle53Data.lean",
    "5669fe204d9608cb9eb3481480d229ab77baedf4323fdbafd88fd3a7961c2abf")
assert mask == literal_eval(tilia.split("def tlxU : List ℕ := ")[1].splitlines()[0])
universe = literal_eval(myrtle.split("def myxUniverse : List MyxRow := ")[1].split("\ndef ")[0].strip())
filtered = {}
for p,c,kids in universe:
    if p not in mask and set(kids)<=filtered.keys():
        filtered[p] = (c,sorted(kids))

# Independently recover the catalogue by a prime sieve and trial division.
def factors(x):
    d = 2
    while d*d<=x:
        while x%d == 0:
            yield d
            x //= d
        d += 1
    if x>1:
        yield x

primes = set(range(2,L))
for q in range(2,242):
    if q in primes:
        primes.difference_update(range(q*q,L,q))
actual = {}
labels = {2,11,17,19,53,79}
for p in sorted(primes-set(mask)-labels):
    if p%6 != 1:
        continue
    kids = [q for q in factors(p+1) if q not in labels]
    if set(kids)<=actual.keys() and len(set(kids))==len(kids):
        actual[p] = (cost(p),kids)
assert filtered == actual
assert list(filtered)[:10] == mandatory
rows = [(p,c,set(children)) for p,(c,children) in filtered.items() if p not in mandatory]
assert len(rows) == 46
assert [p for p,c,kids in rows if p<9600] == optional
print("Myrtle rows",len(universe),"filtered",len(filtered),"optional",len(rows))

# Exact suffix minima and integer lower bounds are computed separately.
scale = 2**62
old = z(2**28)**11
values = [[z(L)**e for e in range(51)]]
lower = [[int(scale*old*t) for t in values[0]]]
for p,c,kids in reversed(rows):
    last, prev = values[-1], lower[-1]
    values.append(last[:c]+[min(last[e],z(p)*last[e-c]) for e in range(c,51)])
    lower.append(prev[:c]+[min(prev[e],p*prev[e-c]//(p+1)) for e in range(c,51)])
values.reverse()
lower.reverse()
assert all(Q(a,scale)<=b for A,B0 in zip(lower,values) for a,b in zip(A,B0))
print("Lower bounds checked",len(values)*51)

far = z(R)**(k+1)
delta = 1+Q(1,2**500)
stats = Counter()
leaves = set()
def visit(i,e,x,free,path):
    stats["visits"] += 1
    if x <= 1:
        stats["lower"] += 1
        return
    if x*far*lower[i][e] > delta*scale:
        assert x*far*values[i][e] > delta
        stats["upper"] += 1
        return
    if i<len(rows):
        p,c,kids = rows[i]
        visit(i+1,e,x,free,path)
        if e>=c and kids<=free:
            visit(i+1,e-c,x*z(p),(free-kids)|{p},path+(p,))
        return
    assert path not in leaves
    leaves.add(path)
    selected = mandatory + list(path)
    assert x == ratio(selected)/target
    j = e + k + 1
    numerator = prod(selected)
    denominator = prod(p+1 for p in selected)
    assert x == Q(numerator, denominator) / target
    assert j <= 23
    assert denominator % 2**32 == 0
    residue24 = (M*(denominator//2**32) % 24, 2*numerator % 24)
    residue3 = (M*denominator*2**28 % 3, 2**60*numerator % 3)
    assert residue24[0] != residue24[1]
    assert j <= 22 or residue3[0] != residue3[1]
    print("Leaf", j, "mod 24", residue24, "mod 3", residue3, "optional", path)

visit(0,budget-k-1,ratio(mandatory)/target,set(mandatory),())
assert stats == Counter(visits=265, lower=10, upper=64) and len(leaves) == 3
print("Visited",stats["visits"],"lower cuts",stats["lower"],"upper cuts",stats["upper"])
print("Leaves",len(leaves))
