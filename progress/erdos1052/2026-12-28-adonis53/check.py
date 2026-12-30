"""Check the support, rational price estimates and remaining counts at index 60.
Use the adjacent signed packages or pass an ember-next path as the only argument.
All comparisons are exact. The Lean proof establishes that the tests suffice.
"""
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
assert budget == 38 and max(mandatory)<2**24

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


# Build the products in two independent orders and restrict the exponent
# of each ordinary prime to at most one, as required by the outside forest.
support = sorted({11, 17, 19, 53, 79} | actual.keys())
assert len(support) == 61
bound = 2**26
products = []
def enumerate_products(value, start):
    products.append(value)
    for i in range(start, len(support)):
        p = support[i]
        if value * p > bound:
            break
        enumerate_products(value * p, i)
enumerate_products(1, 0)
assert len(products) == len(set(products)) == 3647
# Independent breadth-first multiplicative closure.
closure = {1}
frontier = [1]
for value in frontier:
    for p in support:
        n = value * p
        if n > bound:
            break
        if n not in closure:
            closure.add(n)
            frontier.append(n)
assert set(products) == closure
candidates = sorted(2*a - 1 for a in products if 2**24 < 2*a - 1 <= 2**27 and (2*a - 2) % 3072 == 0)
assert len(candidates) == 6
print('Catalogue primes:', len(actual), 'support primes:', len(support))
print('Bounded products:', len(products), 'closure:', len(closure))
print('Candidates:', len(candidates))
for q in candidates:
    f = next(factors(q))
    assert 1 < f < q and q % f == 0
    assert 2**24 < q <= 2**27 and (q - 1) % 3072 == 0
    print(f'{q} = {f} * {q // f}')

# oxsRest permits another use only of the five repeated bases.
repeat = {11, 17, 19, 53, 79}
restricted = []
def enumerate_restricted(value, start):
    restricted.append(value)
    for i in range(start, len(support)):
        p = support[i]
        if value*p > bound:
            break
        enumerate_restricted(value*p, i if p in repeat else i+1)
enumerate_restricted(1, 0)
assert len(restricted) == len(set(restricted))
assert set(restricted) == {a for a in products if all(a % (p*p) for p in actual)}
strict_candidates = sorted(2*a-1 for a in restricted if 2**24 < 2*a-1 <= 2**27 and (2*a-2)%3072 == 0)
print('Restricted products:', len(restricted))
print('Restricted candidates:', len(strict_candidates))
for q in strict_candidates:
    f = next(factors(q))
    assert 1 < f < q and q % f == 0
    print(f'{q} = {f} * {q // f}')
assert len(restricted) == 3523 and len(strict_candidates) == 5
assert set(candidates) - set(strict_candidates) == {33570817}
source = (here / "Adonis53Smooth.lean").read_text()
assert literal_eval(source.split("def adoSupport : List ℕ := ")[1].split("]")[0] + "]") == support
witness = literal_eval(source.split("def adoSieve")[1].split("|| (")[1].split("]")[0] + "]")
assert all(any(1 < f < q and q % f == 0 for f in witness) for q in candidates)
for s in sorted(repeat):
    assert pow(s, 2**(9 if s == 17 else 12), 3072) == 1

# Reconstruct every branch below the 58,000 cutoff. The first comparison
# uses the same scaled integer bound as Lean. Check each cut with fractions.
delta = 1 + Q(1, 2**500)
K = 21
ordinary = z(2**24)**K
strong = z(2**24)*z(2**27)**20
stats = Counter()
leaves = set()
def visit(i, e, r, free, path):
    stats['visits'] += 1
    if r <= 1:
        stats['lower'] += 1
        return
    if r*ordinary*lower[i][e] > delta*scale:
        assert r*ordinary*values[i][e] > delta
        stats['upper'] += 1
        return
    if i < len(rows):
        p, c, kids = rows[i]
        visit(i+1, e, r, free, path)
        if c <= e and kids <= free:
            visit(i+1, e-c, r*z(p), (free-kids)|{p}, path+(p,))
        return

    assert path not in leaves
    leaves.add(path)
    j = e + K
    prefix = mandatory + list(path)
    x = prod(prefix)
    y = prod(q+1 for q in prefix)
    assert 21 <= j <= 55 and y % 2**(55-j) == 0
    a = M * (y // 2**(55-j))
    assert r == Q(2**60*x, M*y) and a % 2 == 1
    for h in range(K, j+1):
        if M*y*2**(5+h) % 3 != 2**60*x % 3:
            stats['mod3'] += 1
            continue
        if r*z(L)**(h-K)*ordinary > delta:
            stats['ratio'] += 1
            continue
        assert h <= 22
        if h == 21:
            assert a % 1536 != (2**(j-K)*x) % 1536
            stats['roots_only'] += 1
            continue
        if r*z(L)*strong > delta:
            stats['tight'] += 1
            continue
        assert j == 22 and r*z(2**22)*strong > delta
        # The extra ordinary prime would have to pass each test below.
        # Also check the larger set permitting repeated ordinary factors.
        gap = r*strong/delta - 1
        assert gap > 0
        lo, hi = max(L, int(1/(r-1))), int(1/gap)
        assert hi < 2**22
        for products_to_check in (restricted, products):
            possible = [2*b-1 for b in products_to_check if b <= 2**21
                        and (a*b - x*(2*b-1)) % 1536 == 0
                        and r*z(2*b-1) > 1 and r*z(2*b-1)*strong <= delta]
            assert not possible, possible
        assert not any(lo <= 2*b-1 <= hi and (a*b-x*(2*b-1)) % 1536 == 0 for b in products)
        print("Extra prime interval", lo, hi, "no compatible product")
        stats['extra'] += 1

visit(0, budget-K, ratio(mandatory)/target, set(mandatory), ())
print("Search states", stats["visits"], "terminal selections", len(leaves))
print("Rejections by remaining count", *(f"{k}={stats[k]}" for k in
      ("mod3","ratio","roots_only","tight","extra")))
assert stats["visits"] == 1244 and len(leaves) == 14
assert [stats[k] for k in ("mod3","ratio","roots_only","tight","extra")] == [15,6,1,1,4]
