"""Check all four valuation bounds and independently optimize over chain prefixes."""
from fractions import Fraction as Q
from pathlib import Path
from math import prod
import re

if not __debug__:
    raise SystemExit('Run with assertions enabled')
root = Path(__file__).resolve().parent
read = lambda f: (root / f).read_text()
data = read('ErysimumData.lean')
complete = read('ErysimumComplete.lean')
prior = read('./EremurusData.lean')
table = read('../2026-12-27-cotinus/CotinusTable.lean').split('def ctiKeys')[0]
coeff = {int(q): int(c) for q, c, _ in re.findall(r'\((\d+), (\d+), (\d+)\)', table)}
assert len(coeff) == 133
base = set(map(int, read('../2026-12-27-clover/CloverComplete.lean').split('def clvForced')[1]
               .split('{')[1].split('}')[0].split(',')))
keys = re.findall(r'\[([0-9, ]+)\]', read('./ElderberryLedger.lean')
                  .split('def eldList')[1].split('def eldZ')[0])
unit = 10**6

def val(x):
    assert x > 0
    return (x & -x).bit_length() - 1

def weight(q):
    return Q(q * unit - coeff[q], (q + 1) * unit)

for i, mode in enumerate(('fortyOne', 'low', 'middle', 'high')):
    def block(src, tag):
        return src.split('def ' + tag + ' :')[1].split('| ' + mode + ' => ')[1]

    cap, need = [int(block(data, tag).split()[0]) for tag in ('eysLimit', 'eysNeed')]
    budget = int(block(prior, 'ermBudget').split()[0])
    reserve = int(block(complete, 'eysReserve').split()[0])
    rows = re.findall(r'\((\d+), (\d+), (\d+), (\d+), (\d+)\)',
                      block(prior, 'ermData').split(']')[0])
    edges = {int(q): (int(f), int(k)) for q, _, _, f, k in rows}
    pairs = re.findall(r'\((\d+), (\d+)\)', block(data, 'eysData').split(']')[0])
    b = {int(q): int(c) for q, c in pairs}
    assert b.keys() == edges.keys() and len(b) == len(pairs) == len(rows)
    drop = {31, 61} if mode in ('low', 'middle') else set()
    fixed = base - drop
    pool = set(map(int, keys[(1, 0, 2, 2)[i]].split(','))) - drop
    starts = pool | fixed
    penalty = {q: 1 / weight(q) for q in pool - fixed}
    total = 0
    for q, (f, k) in edges.items():
        price = b[q] - b.get(f, 0)
        assert 0 < price <= cap * min(8, val(q + 1))
        total += price
        if f:
            assert 0 < q < f and f in b and f not in starts and f not in penalty
            penalty[f] = Q((q*k-2)*unit, k*(q*unit-coeff[q]))
    assert set(b) == fixed | set(penalty)
    assert all(1 + Q(b[q], unit) <= p for q, p in penalty.items())
    gap = total - budget - (need - 1) * cap
    assert 0 < gap <= cap
    assert reserve == 6 + need + sum(val(q+1) for q in drop) == (102, 87, 135, 96)[i]

    # Independent calculation directly with rational ratios and exact valuations.
    alpha = 2 if mode == 'low' else 6
    upper = Q(2, 3) * (1+Q(1, 2**17)) * (1+Q(1, 11**alpha)) * (1+Q(1, 17**8))**4
    tail = 1-2*Q((3730, 2570, 2776, 2776)[i], 10**7)
    ratio = prod(weight(q) for q in pool)*prod(Q(q, q+1) for q in drop)*tail / upper
    assert ratio >= Q(unit, unit+budget)
    best = {0: Q(1)}
    for q in sorted(starts):
        add = {}
        cost = 0
        while q:
            if q not in fixed:
                add[cost] = penalty[q]
            cost += val(q+1)
            q = edges[q][0]
        add[cost] = Q(1)
        nxt = {}
        for a, x in best.items():
            for j, y in add.items():
                nxt[a+j] = min(nxt.get(a+j, x*y), x*y)
        best = nxt
    exact = min(a for a, x in best.items() if ratio*x <= 1)
    assert need == exact
    print(mode, 'vertices', len(edges), 'cap', cap, 'sum', total, 'gap', gap,
          'need', need, 'prefix minimum', exact, 'reserve', reserve)
