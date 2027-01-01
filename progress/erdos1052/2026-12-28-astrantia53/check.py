"""Check the Astrantia53 reserve, shift and counting estimates.

The independent catalogue and suffix arithmetic follow Anemone53.
Run with the parent directory of the published sibling releases.
"""
from ast import literal_eval
from fractions import Fraction as Q
from hashlib import sha256
from collections import Counter
from math import prod
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else here.parent

def locate(package, file):
    for d in [root/package, *sorted(root.glob("20??-??-??-"+package), reverse=True)]:
        if (d/file).is_file():
            return d / file
    raise FileNotFoundError(file)


def read(package, file, digest):
    path = locate(package, file)
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest, path
    return data.decode()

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
assert budget == 38 and max(mandatory)<58000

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

delta=1+Q(1,2**500)
K, T = 22, 2**27
tier = z(T)**K
stats = Counter()
leaves = []

def visit(i, e, r, free, path):
    stats["visits"] += 1
    if r <= 1:
        stats["lower"] += 1
        return
    if r * tier * lower[i][e] > delta * scale:
        assert r * tier * values[i][e] > delta
        stats["upper"] += 1
        return
    if i < len(rows):
        p, c, kids = rows[i]
        visit(i+1, e, r, free, path)
        if c <= e and kids <= free:
            visit(i+1, e-c, r*z(p), (free-kids)|{p}, path+(p,))
        return
    j = e + K
    Z = mandatory + list(path)
    x = prod(Z)
    y = prod(q+1 for q in Z)
    a = M * prod((q+1)>>cost(q) for q in Z)
    assert y*M == a*2**(55-j)
    assert r == Q(2**60*x, M*y)
    leaves.append((j, path))
    for h in range(K, j+1):
        stats["sizes"] += 1
        assert (a*2**(60+h-j) - x*2**60) % 3
        stats["mod 3 cuts"] += 1

visit(0, budget-K, ratio(mandatory)/target, set(mandatory), ())
assert (stats["visits"], stats["sizes"], stats["mod 3 cuts"]) == (248, 1, 1)
assert len(leaves) == 1 and leaves[0][0] == 22
print("Reserve", K, "threshold", T)
print("Catalogue", dict(stats))
print("Remaining budget and optional primes", leaves[0])

assert prod((11, 17, 19, 53, 79)) < 2**24
widths = {}
for B in range(23):
    bits = max(1+6*24 + (n-h)*24 + h*107
               for n in range(55-B+1) for h in range(min(n, 22-B)+1))
    assert bits == 3291-107*B
    widths[B] = bits
assert widths[12] == 2007 and widths[13] == 1900
assert 2 * (2**widths[12]-1) < 2**2048
print("Shift exponents at divisor sums 12 and 13", widths[12], widths[13])

# r roots, h high primes, c in their intersection, b selected from both.
# A high child cannot be a root, so these sets of extra places are disjoint.
cases = 0
for r in range(19):
    for h in range(18):
        for c in range(min(r,h)+1):
            if r+h-c > 21:
                continue
            for b in range(12,c+1):
                for e in range(b-5+1):
                    if e+5 > (r-b)+(h-c):
                        continue
                    cases += 1
                    assert b+e <= 16 and 2*b+e <= 30
assert cases > 0
assert all(b+5 <= 16 for b in range(12))
print("Admissible root and high-prime counts with extras", cases)
