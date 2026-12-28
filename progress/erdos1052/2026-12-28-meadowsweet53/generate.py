"""Write the two paid tables, including exact suffix products, as a Lean module."""
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import prod
from pathlib import Path

here = Path(__file__).resolve().parent
folder = here.parent / '2026-12-28-cost12'
if not folder.exists():
    folder = here.parent / 'eyr'
raw = (folder / 'cost12-tables.json').read_bytes()
if sha256(raw).hexdigest() != 'c308318af9334642610d408b51adad477d0e5c6cb32a8d39134a03fcefc7fc1e':
    raise ValueError('Unexpected price data')
data = json.loads(raw)
weights = {k: Q(w, 10**9) for k, _, _, w in data['outside']}
coef = dict(data['coefficients'])
charges = dict(zip(data['keys'], data['charges'], strict=True))
rates = [Q(10**6 + f, 10**6) for f in data['primary']]


def table(keys):
    binary = joint = Q(1)
    result = []
    for k in reversed(keys):
        w = weights.get(k, Q(1))
        y = Q(10**6 * k - coef.get(k, 10**6), 10**6 * (k + 1))
        a = y * prod(r**e for r, e in zip(rates, charges[k], strict=True))
        binary *= min(1, a)
        joint *= min(1, a/w)
        head = (k, w.numerator, w.denominator, *charges[k], a.numerator, a.denominator)
        floors = (binary.numerator, binary.denominator, joint.numerator, joint.denominator)
        result.append('  ⟨' + ','.join(map(str, head)) + ',\n   ' + ','.join(map(hex, floors)) + '⟩')
    return ',\n'.join(reversed(result))


print('''import Matthiola53Complete

namespace FiveSeedForest

/-- Binary and joint suffixes include the row's own factor. -/
def mswLow : List MttRow := [''')
print(table(data['lowkeys']) + ']')
print('\ndef mswHigh : List MttRow := [')
print(table(data['keys']) + ']')
print('''
def mswRows (b : Bool) : List MttRow := if b then mswLow else mswHigh

theorem msw_size (b : Bool) : (mswRows b).length = (lotPaidOf b).length := by
  cases b <;> decide +kernel

#print axioms msw_size

end FiveSeedForest''')
