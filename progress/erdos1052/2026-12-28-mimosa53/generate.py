"""Write the free factors and grouped masks for the cost-12 support-53 checker."""
from collections import defaultdict
from fractions import Fraction as Q
import gzip
from hashlib import sha256
from itertools import combinations
import json
from math import prod
from pathlib import Path

here = Path(__file__).resolve().parent
folder = here.parent / '2026-12-28-cost12'
if not folder.exists():
    folder = here.parent / 'eyr'


def read(name, digest):
    raw = (folder / name).read_bytes()
    if sha256(raw).hexdigest() != digest:
        raise ValueError('Unexpected input ' + name)
    return json.loads(gzip.decompress(raw) if name.endswith('.gz') else raw)


data = read('cost12-tables.json', 'c308318af9334642610d408b51adad477d0e5c6cb32a8d39134a03fcefc7fc1e')
records = read('cost12-primary14.json.gz', '7dc6442bda21bf06bb7fe62b4d1b314955c686a5ec2f6264bc5c57c3d2f93c30')
weights = {k: Q(w, 10**9) for k, _, _, w in data['outside']}
coef = dict(data['coefficients'])
delta = 1 + Q(1, 2**30)


def y(k):
    return Q(10**6*k - coef.get(k, 10**6), 10**6*(k+1))


def flags(low):
    free = [7, 127, 8191] if low else [7, 31, 127, 8191]
    discount = set(data['discount'])
    if low:
        discount.difference_update(data['omit'])
    cap = Q(2, 3)*delta*(1+Q(1, 11**(2 if low else 6)))*(1+Q(1, 17**8))**4
    base = Q(14001, 14000)**(22 if low else 16)*(1-Q(11, 2**23))/cap
    if low:
        base *= Q(31*61, 32*62)
    tail = (1-Q(1, 805306368))*y(131071)*y(524287)/delta
    result = []
    for size in range(len(free)+1):
        for J in combinations(free, size):
            o = base * prod(weights[k] for k in discount.difference(J))
            a = tail * prod(y(k) for k in J)
            numbers = o.numerator, o.denominator, a.numerator, a.denominator
            result.append('  ⟨' + str(list(J)) + ',\n   ' + ','.join(map(hex, numbers)) + '⟩')
    return ',\n'.join(result)


def groups(rows):
    selections = defaultdict(set)
    for h, G, E in rows:
        selections[tuple(h)].add(frozenset(G+E))
    result = []
    for h, choices in sorted(selections.items()):
        masks = sorted(sorted(X) for X in choices if not any(Y < X for Y in choices))
        result.append('  (' + str(h) + ', [\n    ' + ',\n    '.join(map(str, masks)) + '])')
    return ',\n'.join(result)


print('''import Meadowsweet53Complete

namespace FiveSeedForest

/-- Enumerate free keys as lists so each root carries the actual chosen keys. -/
structure MmxFree where
  keys : List ℕ
  o : ℕ
  od : ℕ
  a : ℕ
  ad : ℕ
''')
for name, low, rows in zip(('Low', 'High'), (True, False), records, strict=True):
    print(f'def mmx{name}Flags : List MmxFree := [')
    print(flags(low) + ']\n')
    print(f'def mmx{name}Groups : List (ChvVector × List (List ℕ)) := [')
    print(groups(rows) + ']\n')
print('''def mmxFlags (b : Bool) := if b then mmxLowFlags else mmxHighFlags
def mmxGroups (b : Bool) := if b then mmxLowGroups else mmxHighGroups

def mmxMasks (b : Bool) (h : ChvVector) : List (List ℕ) :=
  (mmxGroups b).flatMap (fun z => if z.1 = h then z.2 else [])

theorem mmx_size (b : Bool) :
    (mmxFlags b).length = (if b then 8 else 16) ∧ (mmxGroups b).length = 11 ∧
    ((mmxGroups b).flatMap Prod.snd).length = (if b then 66 else 56) := by
  cases b <;> decide +kernel

#print axioms mmx_size

end FiveSeedForest''')
