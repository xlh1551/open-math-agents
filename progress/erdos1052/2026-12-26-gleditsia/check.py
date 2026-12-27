#!/usr/bin/env python3
"""Independent integer checks of the three cuts t = 31, 32, 33."""
from itertools import product
from math import gcd
from collections import Counter

DIGITS = {0, 1, 3, 7}
HIGH = (7, 11, 13, 31, 41)
END = HIGH + (17, 61, 331)
SQUARES = {p: {x * x % p for x in range(p)} for p in END}
HEIGHTS = tuple(h for h in range(1, 60, 4) if gcd(h, 15) == 1)


def check(condition, witness):
    if not condition:
        raise AssertionError(witness)


def high(h, k, p):
    return ((2**(k+1)-1-p) % 15 in DIGITS
            and all((2**(h+k)-p) % v for v in HIGH))


def band(k, p):
    # Read the whole open square interval directly, including either possible floor.
    scale = 2**(k+2)
    return range(p*p // scale, ((p+1)**2-1) // scale + 1)


def low(t, w, k, n):
    shifted = (n + (2**t-2**w-1) * 2**(k+1-t)) % 15
    if shifted not in DIGITS:
        return False
    if k+1 != t:
        return True
    return (n % 8 == 0 or (n % 8 in (1, 5, 7) and shifted == 0)
            or (n % 8 in (2, 6) and shifted == 1)
            or (n % 8 == 4 and shifted == 3))


def endpoint(t, h, w, k, n):
    if k < t or k+t-1 < 27 or (k+t-1) % 4 != w or (4*h+k+t) % 6:
        return False
    if n % 2 or (k >= t+2 and n % 8):
        return False
    value = (n+1)**2 + 2**(k+2*h)*(n+1) - 2**(k+3-t)
    return all(value % v in SQUARES[v] for v in END)


def fails_by(legal):
    # Choose only A = (d-1) mod M. Its first three bits are zero.
    states = {0}
    for i in range(1, 83):
        M = 2**i
        inv = pow(M, -1, 15)
        choices = {0} if i <= 3 else states | {a+M//2 for a in states}
        states = {a for a in choices if (-a*inv) % 15 in DIGITS
                  and legal(M, a, inv)}
        if not states:
            return i
    raise AssertionError(("suffix survives", states))


def quotient_depth(N, D):
    def legal(M, a, inv):
        # The inverse gives the unique second residue for this choice of A.
        y = (N - pow(a+1, -1, M)) % M
        return ((-y*inv) % 15 in DIGITS and (M-y) % 11
                and (M-y) % 13 and (M-1-a+D) % 13)
    return fails_by(legal)


def endpoint_depth(t, k, n):
    q, u = n+1, k+1-t
    return fails_by(lambda M, a, _: ((a+1)**2 + 2**u - (a+1)*q) % M == 0)


def choices(t, w, h, L, N, z, p):
    # A=d-1, Y=floor(A/2^u), X=2^(x+1)+N, F=d*f, Y=X-f.
    X = (pow(2, 2*h+t-2, p)+N) % p
    e, = [a for a in range(12) if a % 6 == 1 and a % 4 == w]
    F = (pow(2, e, p)+1) % p
    bans = {-(1+(z >> (L-j))) * pow(2, -j, p) % p for j in range(L+1)}
    pairs = set()
    for d in range(1, p):
        y = (X-F*pow(d, -1, p)) % p
        if y not in bans:
            pairs.add((d-1, y))
    # Cross-check the inverse and the forbidden residues by direct enumeration.
    direct = {(d-1, g) for d in range(1, p) for g in range(p)
              if (d*g + F - d*X) % p == 0
              and all((2**i*g + (z >> (L-i)) + 1) % p for i in range(L+1))}
    check(pairs == direct, (p, t, w, h, N, z, pairs, direct))
    return sorted(pairs)


def lift(t, w, h, L, n, s, stats):
    N, z = divmod(n, 1 << L)
    y = (N + (1 << t) - (1 << w) - 1) % 15
    primes = (7, 13)
    pairs = [choices(t, w, h, L, N, z, p) for p in primes]
    if not all(pairs):
        stats['no pair'] += 1
        return
    states = {0: pairs}
    stats['visits'] += 1
    for i in range(1, s+1):
        M = 1 << i
        inv = pow(M, -1, 15)
        ch = {}
        for prev, ms in states.items():
            for a in ([prev] if i <= 3 else [prev, prev+M//2]):
                if -a*inv % 15 not in DIGITS:
                    continue
                b = (N-pow(a+1, -1, M)) % M
                if (y-b)*inv % 15 not in DIGITS:
                    continue
                # Remove pairs violating saffron_avoid on A or Y.
                nxt = [[(u, v) for u, v in ls if u != (a-M) % p and v != (b-M) % p]
                       for p, ls in zip(primes, ms)]
                if all(nxt):
                    ch[a] = nxt
        states = ch
        stats['visits'] += len(states)
        if not states:
            return
    stats['reached'] += 1
    for a in states:
        excluded = {(a % (1 << j) - (1 << j)) % 11 for j in range(s+1)}
        check(len(excluded) == 11, ("survivor", h, w, t, n, a))
        stats['A11'] += 1


def search(t, L, s):
    stats = Counter()
    ends = set()
    for h in HEIGHTS:
        tops = {2, 3}
        for k in range(2, t):
            tops = {p for prev, bit in product(tops, (0, 1)) if high(h, k, p := 2*prev+bit)}
        for w in (1, 3):
            states = {(p, n) for p in tops if p < (1 << t)-(1 << (t-1-t//2))
                      for n in band(t-1, p) if low(t, w, t-1, n)}
            stats['start'] += len(states)
            for j in range(L):
                k = t-1+j
                children = set()
                for p, n in states:
                    if k == t+6 and p == 1 << k:
                        continue
                    if k == t+10 and n % 2048 == 0:
                        # Every compatible residue must fail the Zenobia lift.
                        B = n // 2048
                        e, = [a for a in range(12) if a % 6 == 1 and a % 4 == w]
                        for D in range(13):
                            if (D*(2**(2*h+t-2)+B) - (2**e+1)) % 13 == 0:
                                quotient_depth(B, D)
                        stats['early'] += 1
                        continue
                    if endpoint(t, h, w, k, n):
                        ends.add((h, w, k, n))
                    for q in (2*p, 2*p+1):
                        if high(h, k+1, q):
                            children.update((q, b) for b in band(k+1, q)
                                            if b//2 == n and low(t, w, k+1, b))
                states = children
            stats['bottom'] += len(states)
            for p, n in states:
                lift(t, w, h, L, n, s, stats)
    stats['ends'] = len(ends)
    stats['max end'] = max((endpoint_depth(t, k, n) for h, w, k, n in ends), default=0)
    return stats


def masks():
    # Test the 120 input residues directly at each cut.
    for t in (31, 32, 33):
        combined = 0
        for w, b in product((1, 3), (0, 1)):
            mask = sum(1 << ((n+2**t) % 120) for n in range(120)
                       if low(t, w, t-1, n+b))
            base = {1: 108938723484783862970664878080, 3: 6493253915595046458880}[w]
            check(mask == base >> b, (t, w, b, mask))
            combined |= mask
        check(combined == 153504574053254441046200393472, combined)


def main():
    masks()
    expected = {
        31: (1611, 78, 123, 11, 2172, 0, 0, 1, 2),
        32: (1540, 85, 79, 7, 1677, 2, 6, 1, 15),
        33: (2181, 61, 65, 6, 923, 0, 0, 0, 0),
    }
    columns = ('start', 'early', 'bottom', 'no pair', 'visits', 'reached', 'A11', 'ends', 'max end')
    print('t', *columns, sep=' | ')
    check(HEIGHTS == (1, 13, 17, 29, 37, 41, 49, 53), HEIGHTS)
    check(all(pow(2, 60, p) == 1 for p in END if p != 17), END)
    check(all(pow(2, 2*h, 17) == 4 for h in HEIGHTS), HEIGHTS)
    for t in (31, 32, 33):
        stats = search(t, 22, 64)
        row = tuple(stats[key] for key in columns)
        check(row == expected[t], (t, row))
        print(t, *row, sep=' | ')


if __name__ == '__main__':
    main()
