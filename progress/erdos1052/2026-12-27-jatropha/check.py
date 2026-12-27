#!/usr/bin/env python3
"""Check the sign, prefix, and finite square cases with integer arithmetic."""
from collections import Counter
from math import gcd

DIGITS = {0, 1, 3, 7}
HEIGHTS = tuple(h for h in range(1, 60, 4) if gcd(h, 15) == 1)
HIGH = (7, 11, 13, 31, 41)
SQUARES = {7: 23, 13: 5659, 31: 303908791, 41: 1870503675703}
LIMIT = 51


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
    for r, mask in SQUARES.items():
        check(mask == sum(1 << v for v in {x*x % r for x in range(r)}), r)
    check(HEIGHTS == (1, 13, 17, 29, 37, 41, 49, 53), HEIGHTS)


def high(h, m, p):
    return ((2**(m+1)-1-p) % 15 in DIGITS and
            all((2**(h+m)-p) % r for r in HIGH))


def phases():
    for p in range(1, 8, 2):
        pos = [k for k in range(8) if (15*p*k) % 8 == 6]
        neg = [k for k in range(8) if (15*p*k) % 8 == 2]
        expected = ([6], [2]) if p % 4 == 3 else ([2], [6])
        check((pos, neg) == expected, (p, pos, neg))
        print('p mod 8', p, 'positive k mod 8', *pos, 'negative', *neg)
    for t, b in ((30, 9), (90, 12), (150, 14), (210, 15)):
        check(2**b <= t*t < 2**(b+1), (t, b))
    for t, k, c, a, low, expect in ((90, 7, 1, 127, 254, [1]),
                                    (30, 5, 0, 30, 62, [1, 13])):
        check(a*a <= 2**c*t*t, (t, k, c, a))
        remain = [P for P in range(2**k, 2**(k+1)) if 2**(k+2)*a < (P+1)**2
                  and (2**(k+1)-1-P) % 15 in DIGITS]
        check(remain == [low, low+1], remain)
        for P in remain:
            check(all(P >> (k-i) == 2**(i+1)-1 for i in range(1, k)), (k, P))
        allowed = [h for h in HEIGHTS if all(high(h, i, 2**(i+1)-1) for i in range(1, k))]
        check(allowed == expect, (t, allowed))
        print('q-1 >=', t, 'p, prefix length', k, 'values', remain, 'heights', allowed)
    gaps = [g for g in range(120) if g%8 == 1 and g%3 == 1 and g%5 in (1, 4)]
    check(gaps == [1, 49], gaps)
    print('At u=25 and p mod 4 = 3, g mod 120', gaps, 's mod 120', [(g+12)%120 for g in gaps])
    cases = {(u, g, h) for u in range(23, 31, 2) for g in range(88-u, 81)
             for h in HEIGHTS if g%8 == 1 and (4*h+g-4)%6 == 1 and (4*h+g-4)%5 in (1, 4)}
    check(cases == {(u, 73, 13) for u in (23, 25, 27, 29)}, cases)
    print('Remaining (u, g, h mod 60)', sorted(cases))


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
    rows = []
    visits = 0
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
        visits += len(tops)
        if m < 48:
            continue
        u = 2*m - 73
        stats = Counter()
        scale = 2**(m+2)
        target = residue(m, u)
        for p in tops:
            f = p*p // scale
            last = ((p+1)**2 - 1) // scale
            # Try the full open interval before using the odd-quotient shortcut.
            for n in range(f, last+1):
                q = n+1
                if q%120 != target or q >= 1 << m:
                    continue
                check(q == f+1+f%2 and q%2 == 1, (m, p, q))
                stats['launch'] += 1
                value = q*q + (q << (m+2*h)) - (1 << (u+2))
                if any(not ((mask >> (value % r)) & 1) for r, mask in SQUARES.items()):
                    continue
                stats['square'] += 1
                stats['depth'] = max(stats['depth'], reject_at(q, u))
        row = (u, m, len(tops), stats['launch'], stats['square'], stats['depth'])
        rows.append(row)
        print(*row, sep=' | ')
    check(visits == 309590, visits)
    check(rows == [(23,48,30518,606,32,17), (25,49,37028,785,48,33),
                   (27,50,44816,892,50,24), (29,51,54283,723,21,16)], rows)
    print('Prefixes across all levels', visits, 'survivors', 0)


if __name__ == '__main__':
    masks()
    phases()
    print('u | m | prefixes | candidates | after squares | latest rejection')
    search(13)
