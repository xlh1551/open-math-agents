"""Independently check the two separate marked-union interval bounds.

Run with the parent directory of the pinned sibling releases, or place
this checker in a sibling package directory and omit the argument.
"""
from argparse import ArgumentParser
from ast import literal_eval
from bisect import bisect_right
from fractions import Fraction as Q
from hashlib import sha256
from collections import Counter
from math import floor, gcd, prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")
parser = ArgumentParser(description=__doc__)
parser.add_argument("sibling_directory", nargs="?", type=Path)
parser.add_argument("--profile", action="store_true", help="include individual scan records")
args = parser.parse_args()
here = Path(__file__).resolve().parent
root = args.sibling_directory.resolve() if args.sibling_directory else here.parent


def bluebell_source(name):
    for directory in (here, here.parent / "union19"):
        path = directory / name
        if path.is_file():
            return path.read_text()
    raise FileNotFoundError(name)


def definition(source, name):
    match = re.search(rf"^def {name}\b[^=]*:=\n(.*?)(?=\n[^ \t\n]|\Z)", source, re.M | re.S)
    assert match, name
    return match[1].strip()


def bucket_cuts(source, name):
    # Parse the whole restricted if/else expression, including both branches.
    tokens = iter(definition(source, name).split())

    def parse(lower, upper):
        token = next(tokens)
        if token.isdecimal():
            return [(lower, int(token))]
        assert token == "if" and next(tokens) == "u" and next(tokens) == "<"
        pivot = int(next(tokens))
        assert lower < pivot and (upper is None or pivot < upper)
        assert next(tokens) == "then"
        left = parse(lower, pivot)
        assert next(tokens) == "else"
        return left + parse(pivot, upper)

    intervals = parse(0, None)
    assert next(tokens, None) is None
    assert [index for _, index in intervals] == list(range(len(intervals)))
    return [lower for lower, _ in intervals[1:]]


def route_constants(source):
    def disjuncts(name):
        body = definition(source, name).replace("decide", "")
        return [term.translate(str.maketrans("", "", "()")).strip()
                for term in re.split(r"\|\||∨", body)]

    busy = set()
    for term in disjuncts("blbBusy"):
        match = re.fullmatch(r"x\s*={1,2}\s*(\d+)\s*(?:&&|∧)\s*h\s*={1,2}\s*(\d+)", term)
        assert match, term
        busy.add(tuple(map(int, match.groups())))
    special = set()
    for term in disjuncts("blbSpecial"):
        match = re.fullmatch(r"p\s*={1,2}\s*(\d+)", term)
        assert match, term
        special.add(int(match[1]))
    return busy, special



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

delta = 1 + Q(1, 2**500)
K, T, H = 20, 2**27, 2**107
high_count = 11
high_factor = z(H)**high_count
marked_factor = {k: z(T)**k for k in range(high_count, K + 1)}
support = (11, 17, 19, 53, 79)

ajuga = read("ajuga53", "Ajuga53Search.lean",
             "cd5afc8cd6d4c1119c72528881c3c385869b3c4cf37adfe2ca9228db19c05983")
sieve = literal_eval(ajuga.split("def ajuDivisors : List ℕ :=")[1].split("]", 1)[0].strip() + "]")
assert len(set(sieve)) == 100 and all(p in primes for p in sieve)
sieve_product = prod(sieve)

stats = Counter()
depths = Counter()
tops = {}
terminal = Counter()
terminal_nodes = Counter()
terminal_prefix = {}
node_profiles = {}
closed_nodes = {}
max_scan_top = 0


def powers_below(limit, factors, index=0):
    """Enumerate odd divisors by a unique exponent vector."""
    if index == len(factors):
        yield 1
        return
    prime, squarefree = factors[index]
    power = 1
    while power <= limit:
        for rest in powers_below(limit // power, factors, index + 1):
            yield power * rest
        if squarefree and power == prime:
            break
        power *= prime


def interval(ratio, h, k, low):
    lower_endpoint = max(low, floor(1 / (ratio - 1)) + 1)
    upper_endpoint = floor(h / (1 - delta / ratio))
    for count, factor in ((k, marked_factor[k]), (high_count, high_factor)):
        adjusted = ratio * factor
        if adjusted > delta:
            upper_endpoint = min(upper_endpoint, floor((h - count) / (1 - delta / adjusted)))
    return lower_endpoint, upper_endpoint


def scan(x, a, h, j, k, low, free, origin, path):
    assert high_count <= k <= h <= j <= 55
    assert a % M == 0 and a % 2 == 1 and x % 2 == 1 and x % 3 == 1
    assert all(79 < q < low for q in free)
    if (a * 2**(60 + h - j) - x * 2**60) % 3:
        stats["mod 3 cuts"] += 1
        assert (origin, path) not in closed_nodes
        closed_nodes[origin, path] = h, j, k, 0, 0, "mod3"
        return

    ratio = Q(2**60 * x, a * 2**(55 - j))
    assert ratio > delta and len(path) < 4, (origin, path, h, j, ratio)
    depths[len(path)] += 1
    lower_endpoint, upper_endpoint = interval(ratio, h, k, low)
    tops[h - k] = max(tops.get(h - k, 0), upper_endpoint)
    if upper_endpoint <= lower_endpoint:
        stats["empty"] += 1
        assert (origin, path) not in closed_nodes
        closed_nodes[origin, path] = h, j, k, lower_endpoint, upper_endpoint, "empty"
        return
    assert upper_endpoint < H and h > high_count, (origin, path, h, j, k, upper_endpoint)
    global max_scan_top
    max_scan_top = max(max_scan_top, upper_endpoint)
    factors = tuple((p, False) for p in support) + tuple((p, True) for p in sorted(free))
    products_by_valuation = Counter()
    in_range_by_valuation = Counter()
    transitions = 0
    for valuation in range(1, j - h + 2):
        shift = 2**valuation
        limit = upper_endpoint // shift
        if limit == 0:
            continue
        products = list(powers_below(limit, factors))
        assert len(products) == len(set(products)) and all(0 < w <= limit and w % 2 == 1 for w in products)
        products_by_valuation[valuation] = len(products)
        for odd in products:
            p = shift * odd - 1
            assert p + 1 <= upper_endpoint
            if p < lower_endpoint:
                continue
            possible_root = p > T and p % 3072 == 1
            if possible_root:
                assert valuation == 1 and odd % 1536 == 1
            next_k = max(high_count, k - int(possible_root))
            if next_k > h - 1:
                assert k == h and not possible_root
                stats["mark cuts"] += 1
                continue
            stats["in range"] += 1
            in_range_by_valuation[valuation] += 1
            if p % 6 != 1:
                continue
            assert p > max(sieve)
            if gcd(p, sieve_product) != 1:
                stats["gcd cuts"] += 1
                continue
            if pow(2, p - 1, p) != 1:
                stats["Fermat cuts"] += 1
                continue
            stats["survivors"] += 1
            transitions += 1
            child_free = free.difference(q for q in free if odd % q == 0) | {p}
            scan(x * p, a * odd, h - 1, j - valuation, next_k, p + 1, child_free, origin, path + (p,))

    tested = sum(products_by_valuation.values())
    assert tested > 0 and (origin, path) not in node_profiles
    node_profiles[origin, path] = (h, j, k, lower_endpoint, upper_endpoint,
                                  products_by_valuation, in_range_by_valuation, transitions)
    stats["products"] += tested
    terminal[origin] += tested
    terminal_nodes[origin] += 1


def visit(i, e, r, free, path):
    stats["visits"] += 1
    if r <= 1:
        return
    if r * marked_factor[K] * lower[i][e] > delta * scale:
        assert r * marked_factor[K] * values[i][e] > delta
        return
    if i < len(rows):
        p, cost_p, kids = rows[i]
        visit(i + 1, e, r, free, path)
        if cost_p <= e and kids <= free:
            visit(i + 1, e - cost_p, r * z(p), (free - kids) | {p}, path + (p,))
        return
    j = e + K
    chosen = mandatory + list(path)
    x = prod(chosen)
    denominator = prod(q + 1 for q in chosen)
    a = M * prod((q + 1) >> cost(q) for q in chosen)
    assert denominator * M == a * 2**(55 - j)
    assert r == Q(2**60 * x, M * denominator)
    stats["leaves"] += 1
    for h in range(K, j + 1):
        stats["sizes"] += 1
        origin = x, h
        assert origin not in terminal
        terminal[origin] = 0
        terminal_prefix[origin] = tuple(p for p in path if p < rows[13][0])
        scan(x, a, h, j, K, L, free, origin, ())


visit(0, budget - K, ratio(mandatory) / target, set(mandatory), ())
expected = {
    "visits": 4658, "leaves": 85, "sizes": 195, "mod 3 cuts": 103, "products": 1452937,
    "empty": 48, "in range": 8613, "gcd cuts": 3857, "Fermat cuts": 273,
    "survivors": 717, "mark cuts": 455727,
}
assert stats == expected, stats
assert depths == {0: 92, 1: 149, 2: 555, 3: 13}, depths
assert tops == {0: 4169611025010, 1: 4405303108, 2: 6353540, 3: 71395}, tops
assert stats["sizes"] + stats["survivors"] == sum(depths.values()) + stats["mod 3 cuts"]
assert len(terminal) == stats["sizes"] and terminal.total() == stats["products"]
assert terminal_nodes.total() == len(node_profiles) == sum(depths.values()) - stats["empty"]
assert len(closed_nodes) == stats["mod 3 cuts"] + stats["empty"]
assert set(node_profiles).isdisjoint(closed_nodes)
assert 1 <= max_scan_top < 2**46 and stats["products"] < 5_000_000

route = bluebell_source("Bluebell53Route.lean")
buckets = bluebell_source("Bluebell53Buckets.lean")
busy, special = route_constants(route)
selectors = {
    "blbFirst": "(d != 3) || (!blbSpecial p && blbA p == s)",
    "blbSecond": "(d != 3 || blbSpecial p) && (d != 2 || blbB p == s)",
    "blbOrdinary": "blbEarly (fun _ => true) (fun x h => !blbBusy x h) (fun _ _ _ _ => true)",
    "blbMajor": "blbEarly (fun _ => true) blbBusy (blbFirst s)",
    "blbMinor": "blbEarly (fun _ => true) blbBusy (blbSecond s)",
}
for name, body in selectors.items():
    assert " ".join(definition(route, name).split()) == body, name
first_cuts, second_cuts = bucket_cuts(buckets, "blbA"), bucket_cuts(buckets, "blbB")
assert len(first_cuts) == 7 and len(second_cuts) == 15
assert busy == {origin for origin, tested in terminal.items() if tested > 50000}
assert special == {2166721, 2493877, 2650537, 3245401}

ordinary = 0
major = [0] * (len(first_cuts) + 1)
minor = [0] * (len(second_cuts) + 1)
root_replay = first_replay = 0
for (origin, path), profile in node_profiles.items():
    tested = profile[5].total()
    if origin not in busy:
        ordinary += tested
    elif not path:
        root_replay += tested
    elif path[0] not in special:
        major[bisect_right(first_cuts, path[0])] += tested
    elif len(path) == 1:
        first_replay += tested
    else:
        minor[bisect_right(second_cuts, path[1])] += tested

assert ordinary + root_replay + first_replay + sum(major) + sum(minor) == stats["products"]
major = [count + root_replay for count in major]
minor = [count + root_replay + first_replay for count in minor]
assert ordinary == 27381 and root_replay == 3064 and first_replay == 7389
assert major == [68791, 67312, 68000, 69026, 69294, 69223, 69541, 64353]
assert minor == [67662, 69160, 69649, 54743, 68987, 62711, 67791, 68604,
                 66984, 67234, 67189, 69691, 66809, 67343, 67646, 59120]

print("Uniform catalogue, all exponents, separate marked and high endpoints")
print("Stats", {name: stats[name] for name in expected})
print("Visits after cuts by depth", dict(sorted(depths.items())))
print("Largest shift bound per h-k", dict(sorted(tops.items())))
print("Maximum nonempty scan endpoint", max_scan_top)
print("Unresolved", 0)
print("Busy terminal pairs (x, h), subtree products and scan nodes")
for origin in sorted(busy):
    print("Busy", *origin, terminal[origin], terminal_nodes[origin])
print("Largest single scan", max(profile[5].total() for profile in node_profiles.values()))
print("Ordinary products", ordinary)
print("First-coordinate products including root replay", major)
print("Second-coordinate products including both ancestor replays", minor)
if args.profile:
    print("Terminal pairs (x, h), subtree products, scan nodes and selected primes in the first 13 rows")
    for origin, count in sorted(terminal.items(), key=lambda item: (-item[1], item[0])):
        print("Terminal", *origin, count, terminal_nodes[origin], terminal_prefix[origin])
    print("Node\tx\th_initial\tpath_length\tpath\tproducts\th\tj\tk\tlo\ttop\tstatus\tin_range\ttransitions")
    for origin, path in sorted(node_profiles.keys() | closed_nodes.keys()):
        if (origin, path) in closed_nodes:
            h, j, k, lo, top, status = closed_nodes[origin, path]
            tested, in_range, transitions = 0, Counter(), 0
        else:
            h, j, k, lo, top, counts, in_range, transitions = node_profiles[origin, path]
            tested, status = counts.total(), "scan"
        print("Node", *origin, len(path), ",".join(map(str, path)), tested, h, j, k, lo, top,
              status, in_range.total(), transitions, sep="\t")
print("Arithmetic screen closed")
