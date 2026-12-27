#!/usr/bin/env python3
"""Check the lower gap by direct enumeration, including a run without square filters."""
from collections import Counter
from math import gcd

DIGITS = {0, 1, 3, 7}
HEIGHTS = tuple(h for h in range(1, 60, 4) if gcd(h, 15) == 1)
HIGH = (7, 11, 13, 31, 41)
MASKS = (475368975085586025561263702400, 664613999749375078929698246956679169,
         6442450950, 664613997892457936452325742605631489)
SQUARES = {7: 23, 13: 5659, 31: 303908791, 41: 1870503675703}
LIMIT = 43


def check(test, witness):
    if not test:
        raise AssertionError(witness)


def residue(m, u):
    # Use j = m + 2h - u - 2 with a large h congruent to 1 modulo 4.
    j = m + 2*101 - u - 2
    direct = (2**u * (2**j - 1)**2 + 1) % 120
    v = 1 if u == 1 else (3 if u % 4 == 3 else 5)
    compressed = (2**v * (2**((m % 4 + 9 - v) % 4 + 3) + 119)**2 + 1) % 120
    check(j >= 3 and direct == compressed, (m, u, j))
    return direct


def masks():
    for m in range(4):
        residues = {residue(m, u) for u in range(1, 2*LIMIT, 2)}
        expected = sum(1 << f for f in range(120) if (f + 1 + f%2) % 120 in residues)
        check(MASKS[m] == expected, (m, residues))
    for r, mask in SQUARES.items():
        check(mask == sum(1 << v for v in {x*x % r for x in range(r)}), r)
    check(HEIGHTS == (1, 13, 17, 29, 37, 41, 49, 53), HEIGHTS)


def high(h, m, p):
    return ((2**(m+1)-1-p) % 15 in DIGITS and
            all((2**(h+m)-p) % r for r in HIGH))


def candidates(h, m):
    # Independent of the finite index range used in Lean.
    direct = {u for u in range(1, 2*m-2, 2) if (4*h+2*m-u-4) % 6 == 1}
    indexed = {(4*h+2*m+1) % 6 + 6*i for i in range((2*m+2)//6)}
    check(direct == {u for u in indexed if u+3 <= 2*m}, (h, m))
    table = {}
    for u in direct:
        table.setdefault(residue(m, u), []).append(u)
    return table


def reject_at(q, u):
    # At each step enumerate both extensions of the previous low bits.
    # Exactly one solves the congruence since q is odd and 2^u is even.
    a = 0
    for i in range(1, 83):
        mod = 1 << i
        roots = [b for b in (a, a+mod//2)
                 if (((b+1)**2 << u) + 1 - (b+1)*q) % mod == 0]
        check(len(roots) == 1, (q, u, i, roots))
        a, = roots
        if (i <= 3 and a) or (-a*pow(mod, -1, 15)) % 15 not in DIGITS:
            return i
    raise AssertionError(('survived depth 82', q, u, a))


def search(h):
    stats = Counter()
    tops = {2, 3}
    fast = {}
    wait = {0: 0, 1: 3, 3: 2, 7: 1}
    for m in range(2, LIMIT+1):
        tops = {p for parent in tops for p in (2*parent, 2*parent+1) if high(h, m, p)}
        if m == 2:
            fast = {p: wait[(7-p) % 15] for p in tops}
        else:
            nxt = {2*p: (r-1 if r else 3) for p, r in fast.items()}
            nxt.update({2*p+1: 0 for p, r in fast.items()
                        if r == 0 and all((2**(h+m)-2*p-1) % v for v in HIGH)})
            fast = nxt
        check(tops == fast.keys(), (h, m, 'prefix sets'))
        check(all(wait[(2**(m+1)-p-1) % 15] == r for p, r in fast.items()), (h, m))
        stats['nodes'] += len(tops)
        if m < 3:
            continue
        choices = candidates(h, m)
        scale = 2**(m+2)
        for p in tops:
            f = p*p // scale
            allowed = (MASKS[m % 4] >> (f % 120)) & 1
            stats['gate'] += allowed
            # Read the entire open square interval, even when the mask is zero.
            last = ((p+1)**2 - 1) // scale
            for n in range(f, last+1):
                q = n + 1
                if q % 2 == 0 or q >= 2**m:
                    continue
                check(q == f+1+f%2, (m, p, q))
                for u in choices.get(q % 120, ()):
                    check(allowed, (h, m, p, u))
                    depth = reject_at(q, u)
                    stats['launch'] += 1
                    stats['max'] = max(stats['max'], depth)
                    value = q*q + (q << (m+2*h)) - (1 << (u+2))
                    if all(mask >> (value % r) & 1 for r, mask in SQUARES.items()):
                        stats['filtered'] += 1
                        stats['steps'] += depth
                        stats['last'] = max(stats['last'], depth)
    return stats


def main():
    masks()
    columns = ('nodes', 'gate', 'launch', 'max', 'filtered', 'steps', 'last')
    print('h mod 60', *columns, sep=' | ')
    total = Counter()
    for h in HEIGHTS:
        row = search(h)
        for k in columns:
            total[k] = max(total[k], row[k]) if k in ('max', 'last') else total[k] + row[k]
        print(h, *(row[k] for k in columns), sep=' | ')
    print('combined', *(total[k] for k in columns), sep=' | ')
    check(tuple(total[k] for k in columns) == (351865, 19291, 90976, 82, 4724, 45070, 67), total)
    print('No surviving low words, even without the four square tests.')


if __name__ == '__main__':
    main()
