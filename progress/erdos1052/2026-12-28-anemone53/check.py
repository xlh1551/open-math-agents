"""Replay the 18 Anemone53 gates with exact rational arithmetic.

Run python3 -B check.py among pinned sibling releases or pass their parent.
The independent catalogue and direct ordered traversal come from Anagallis53.
"""
from ast import literal_eval
from bisect import bisect_right
from fractions import Fraction as Q
from hashlib import sha256
from collections import Counter, defaultdict
from math import gcd, prod
from pathlib import Path
import re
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
K=18
sieve = [
    5,7,11,13,17,19,23,29,31,37,41,43,47,53,61,67,71,73,79,83,89,97,101,
    103,107,109,113,127,131,137,139,151,167,173,179,197,199,211,223,227,
    229,241,263,269,277,283,311,317,331,353,409,421,449,457,487,499,523,
    563,569,593,607,613,641,659,691,709,751,877,883,929,941,977,1033,1049,
    1123,1151,1201,1303,1327,1423,1427,1543,1607,1747,1933,2137,2591,2633,
    2741,2749,3011,3539,4217,4261,4547,4643,4657,5689,10589,16657]
assert len(sieve)==100 and min(sieve)>1 and max(sieve)<L

sieve_product=prod(sieve)
def products(free,top):
    support=sorted((11,17,19,53,79,*free))
    W=[]
    def visit_product(value,start):
        W.append(value)
        for idx in range(start,len(support)):
            s=support[idx]
            if value*s>top: break
            visit_product(value*s,idx if s in (11,17,19,53,79) else idx+1)
    visit_product(1,0)
    assert len(W)==len(set(W))
    return W

ajuga = read("ajuga53", "Ajuga53Search.lean",
             "cd5afc8cd6d4c1119c72528881c3c385869b3c4cf37adfe2ca9228db19c05983")
assert literal_eval(ajuga.split("def ajuDivisors : List ℕ :=")[1].split("]",1)[0].strip()+"]") == sieve
T=2**107
tier=z(T)**K


DEPTH = 13
FUEL = 5
SPECIAL = 2166721
FOCUS = (
    3713089384718542288192887878103017868440149927270053523069,
    3265426320316525177112299452043639062416569549449136291501,
    41708266708043810152949204762806305802357099341835976781993337,
)
BUSY = (
    (78295126882229324171621603961650333799562088087141940861319477, 22),
    (67997805902350664923676355711700566224744465618096490167962597, 22),
    (2378914408226694799693763792056183264049041875160298607714553962469, 21),
)
CUTS = (
    3593507126184979564825653721304823181040115450460446590191,
    5179220999384553601508655751000410505694411938636033376629,
    5617416647593165704831359399279279146073366027485579752259,
    7012332470893195154250024797569032221405152515827520673561,
    8944513555231355383433241424577805233188312104189572545999,
    64463109192552378248403370946932242315588165334894249339014793,
)
OTHER = tuple(f'Other{i:02}' for i in range(7))
ORDINARY = tuple(f'Ordinary{i}' for i in range(2))
MAJOR = tuple(f'Major{i}' for i in range(6))
MINOR = tuple(f'Minor{i}' for i in range(3))


def lean_body(source, name):
    start = source.index(f'\ndef {name} ')
    return source[start:].split(':=', 1)[1].split('\n\n', 1)[0].strip()


def compact(source):
    return ''.join(source.split())


def check_route():
    own_files = here if (here / 'Anemone53Route.lean').is_file() else (
        locate('anemone53', 'Anemone53Route.lean').parent)
    route = (own_files / 'Anemone53Route.lean').read_text()
    heads = f'anxEarly {K} (2^107) {FUEL} {DEPTH}'
    open_terminal = '(fun _ _ => true)'
    open_permit = '(fun _ _ _ _ => true)'
    definitions = {
        'aemFocus': ' || '.join(f'u == {u}' for u in FOCUS),
        'aemOther': f'{heads} (fun u => !aemFocus u && b u == s) {open_terminal} {open_permit}',
        'aemOrdinary': f'{heads} aemFocus (fun x h => !alyBusy x h && ((x/856%3 == 2) == s)) {open_permit}',
        'aemMajor': f'{heads} aemFocus alyBusy (alyFirst 3 {SPECIAL} (fun p => p/1214%6) s)',
        'aemMinor': f'{heads} aemFocus alyBusy (alySecond 3 {SPECIAL} (fun q => q/2898%3) s)',
    }
    for name, body in definitions.items():
        assert compact(lean_body(route, name)) == compact(body), name
    aly_route = locate('alyssum53', 'Alyssum53Route.lean').read_text()
    assert compact(lean_body(aly_route, 'alyFirst')) == compact(
        '(d != f+1) || (p != special && b p == s)')
    assert compact(lean_body(aly_route, 'alySecond')) == compact(
        '(d != f+1 || p == special) && (d != f || c p == s)')
    aly_complete = locate('alyssum53', 'Alyssum53Complete.lean').read_text()
    assert compact(lean_body(aly_complete, 'alyBusy')) == compact(
        f'(h == 22 && (x == {BUSY[0][0]} || x == {BUSY[1][0]})) || '
        f'(h == 21 && x == {BUSY[2][0]})')

    # Evaluate the emitted decision tree and check every boundary of either
    # partition. Between successive boundaries all predicates are constant.
    source = (own_files / 'Anemone53Buckets.lean').read_text()
    body = lean_body(source, 'aemBucket')
    words = re.findall(r'\d+|[a-z]+|<', body)
    assert ''.join(words) == compact(body)
    tokens = iter(words)

    def parse():
        token = next(tokens)
        if token != 'if':
            return int(token)
        assert next(tokens) == 'u' and next(tokens) == '<'
        bound = int(next(tokens))
        assert next(tokens) == 'then'
        lower = parse()
        assert next(tokens) == 'else'
        higher = parse()
        return bound, lower, higher

    tree = parse()
    assert next(tokens, None) is None

    def thresholds(node):
        if isinstance(node, int):
            return []
        bound, lower, higher = node
        return [bound, *thresholds(lower), *thresholds(higher)]

    def bucket(u):
        node = tree
        while not isinstance(node, int):
            bound, lower, higher = node
            node = lower if u < bound else higher
        return node

    assert tuple(sorted(thresholds(tree))) == CUTS
    assert all(bucket(u) == bisect_right(CUTS, u) for u in (0, *CUTS))

    for stem, gates in (
        ('Other', tuple(f'aemOther aemBucket {i}' for i in range(7))),
        ('Ordinary', ('aemOrdinary false', 'aemOrdinary true')),
        ('Major', tuple(f'aemMajor {i}' for i in range(6))),
        ('Minor', tuple(f'aemMinor {i}' for i in range(3))),
    ):
        names = {'Other': OTHER, 'Ordinary': ORDINARY, 'Major': MAJOR, 'Minor': MINOR}[stem]
        for name, gate in zip(names, gates, strict=True):
            decision = (own_files / f'Anemone53{name}.lean').read_text()
            assert f'theorem aem{name} : {gate} = true := by\n  decide +kernel' in decision
    return bucket


def search(free, r, h, j, a, x, permit, record, stats, depths, low=L, path=()):
    assert r == Q(2**60*x, a*2**(55-j))
    assert all(79 < q < low for q in free)
    assert K <= h <= j <= 55 and a % M == 0 and a % 2 == 1 and x % 2 == 1 and x % 3 == 1
    stats['nodes'] += 1
    assert len(path) < FUEL
    if (a*2**(60+h-j)-x*2**60) % 3:
        stats['mod 3 cuts'] += 1
        record(path, 'mod3')
        return
    assert r > delta
    depths[len(path)] += 1
    lo = max(low, int(1/(r-1))+1)
    top = int(h*r/(r-delta))
    v = r*tier
    if v > delta:
        top = min(top, int((h-K)*v/(v-delta)))
    assert top < T
    if top <= lo:
        stats['empty'] += 1
        record(path, 'empty')
        return
    record(path, 'scan')
    assert h > K
    for i in range(1, j-h+2):
        d = 2**i
        if d > top:
            continue
        for w in products(free, top//d):
            stats['products'] += 1
            p = d*w-1
            assert p+1 <= top and cost(p) == i
            if p < lo:
                continue
            stats['in range'] += 1
            if not permit(FUEL-1-len(path), p):
                stats['blocked'] += 1
                continue
            edge = path + (p,)
            if p % 6 != 1:
                record(edge, 'mod6')
                continue
            assert 16657 < p
            stats['gcd tests'] += 1
            if gcd(p, sieve_product) != 1:
                record(edge, 'gcd')
                continue
            stats['Fermat tests'] += 1
            if pow(2, p-1, p) != 1:
                record(edge, 'Fermat')
                continue
            stats['survivors'] += 1
            record(edge, 'survivor')
            nf = {q for q in free if (p+1) % q != 0} | {p}
            search(nf, r*z(p), h-1, j-i, a*w, x*p,
                   permit, record, stats, depths, p+1, edge)


def catalogue(early):
    stats = Counter()
    args_by_origin = {}

    def visit(i, e, r, free, path, front=None):
        if i == DEPTH:
            front = prod(mandatory)*prod(path)
            stats['gates'] += 1
            if not early(front):
                return
        stats['visits'] += 1
        if r <= 1 or r*tier*lower[i][e] > delta*scale:
            return
        if i < len(rows):
            p, c, kids = rows[i]
            visit(i+1, e, r, free, path, front)
            if c <= e and kids <= free:
                visit(i+1, e-c, r*z(p), (free-kids)|{p}, path+(p,), front)
            return
        j = e+K
        selected = mandatory + list(path)
        x = prod(selected)
        y = prod(q+1 for q in selected)
        a = M*prod((q+1) >> cost(q) for q in selected)
        assert front is not None and y*M == a*2**(55-j) and r == Q(2**60*x, M*y)
        stats['leaves'] += 1
        for h in range(K, j+1):
            stats['sizes'] += 1
            assert (x, h) not in args_by_origin
            args_by_origin[x, h] = (front, (free, r, h, j, a, x))

    visit(0, budget-K, ratio(mandatory)/target, set(mandatory), ())
    assert stats['gates'] == 598
    return args_by_origin, stats


def accept_all(*_):
    return True


def ordered(args_by_origin, gate, permit):
    stats = Counter()
    depths = Counter()
    events = set()

    def record(path, status):
        event = origin, path, status
        assert event not in events
        events.add(event)

    for origin, (_, args) in args_by_origin.items():
        if gate(*origin):
            search(*args, permit, record, stats, depths)
    assert len(events) == stats['nodes'] + stats['in range'] - stats['blocked']
    return events, stats, depths


def weight(stats):
    return (20*stats['nodes'] + stats['products'] +
            2*stats['gcd tests'] + 4*stats['Fermat tests'])


def main():
    bucket = check_route()
    initial, ungated_catalogue = catalogue(accept_all)
    assert ungated_catalogue == {'visits': 48423, 'leaves': 2017, 'sizes': 5540, 'gates': 598}
    full, stats, depths = ordered(initial, accept_all, accept_all)
    assert stats == {
        'nodes': 17660, 'products': 815850, 'in range': 133144,
        'gcd tests': 70201, 'Fermat tests': 16278, 'survivors': 12120,
        'mod 3 cuts': 2779, 'empty': 12817,
    }
    assert depths == {0: 2761, 1: 1852, 2: 3307, 3: 6892, 4: 69}
    assert len(full) == 150804
    assert {initial[origin][0] for origin in BUSY} == set(FOCUS)
    focused, cat_focus = catalogue(FOCUS.__contains__)
    assert cat_focus == {'visits': 1680, 'leaves': 28, 'sizes': 112, 'gates': 598}
    print('Checked emitted routing, 18 decisions and 598 depth-13 gate calls per piece.')
    print('Piece visits leaves sizes products Fermat weight events')
    ownership = defaultdict(set)

    def piece(name, args, cats, gate, permit):
        events, work, _ = ordered(args, gate, permit)
        for event in events:
            ownership[event].add(name)
        print(name, cats['visits'], cats['leaves'], cats['sizes'],
              work['products'], work['Fermat tests'], weight(work), len(events))

    covered_origins = set(focused)
    for i, name in enumerate(OTHER):
        args, cats = catalogue(lambda u: u not in FOCUS and bucket(u) == i)
        assert covered_origins.isdisjoint(args)
        covered_origins.update(args)
        piece(name, args, cats, accept_all, accept_all)
    assert covered_origins == set(initial)

    for i, name in enumerate(ORDINARY):
        piece(name, focused, cat_focus,
              lambda x, h: (x, h) not in BUSY and (x//856 % 3 == 2) == bool(i), accept_all)
    for i, name in enumerate(MAJOR):
        piece(name, focused, cat_focus, lambda x, h: (x, h) in BUSY,
              lambda d, p: d != 4 or (p != SPECIAL and p//1214 % 6 == i))
    for i, name in enumerate(MINOR):
        piece(name, focused, cat_focus, lambda x, h: (x, h) in BUSY,
              lambda d, p: (d != 4 or p == SPECIAL) and (d != 3 or p//2898 % 3 == i))

    def assigned(origin, path):
        front, _ = initial[origin]
        if front not in FOCUS:
            return {OTHER[bisect_right(CUTS, front)]}
        if origin not in BUSY:
            return {ORDINARY[origin[0]//856 % 3 == 2]}
        if not path:
            return set(MAJOR + MINOR)
        if path[0] != SPECIAL:
            return {MAJOR[path[0]//1214 % 6]}
        if len(path) == 1:
            return set(MINOR)
        return {MINOR[path[1]//2898 % 3]}

    assert ownership.keys() == full
    assert all(names == assigned(origin, path) for (origin, path, _), names in ownership.items())
    copies = Counter(map(len, ownership.values()))
    assert copies == {1: 150799, 3: 2, 9: 3}
    print('Matched all 150804 ordered events. Copies per event:', dict(sorted(copies.items())))


if __name__ == '__main__':
    main()
