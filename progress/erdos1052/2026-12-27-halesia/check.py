#!/usr/bin/env python3
"""Independent integer checks of the five general cuts and two special prime-square cuts."""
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


def check_prefixes():
    # Start again with all four possible leading words. Check the countdown
    # against the original residue tests after every generation.
    total = 0
    wait = {0: 0, 1: 3, 3: 2, 7: 1}
    for h in HEIGHTS:
        tops = {p for p in range(4, 8) if high(h, 2, p)}
        fast = {p: wait[(7-p) % 15] for p in tops}
        total += len(tops)
        for k in range(3, 38):
            tops = {q for p in tops for q in (2*p, 2*p+1) if high(h, k, q)}
            nxt = {2*p: r-1 if r else 3 for p, r in fast.items()}
            for p, r in fast.items():
                if r == 0 and all((2**(h+k)-2*p-1) % v for v in HIGH):
                    nxt[2*p+1] = 0
            fast = nxt
            check(fast.keys() == tops, ("prefix set", h, k))
            check(all(r == wait[(2**(k+1)-p-1) % 15] for p, r in fast.items()),
                  ("forced steps", h, k))
            total += len(tops)
    check(total == 110196, total)
    print("High prefixes through depth 37", total)


def forced_children(h, w, t, k, p, n):
    # Nonzero high and low digits force the next bits to 0 and 1 respectively.
    top = (2**(k+1) - 1 - p) % 15
    bottom = (n + (2**t - 2**w - 1) * 2**(k+1-t)) % 15
    check(top in DIGITS and bottom in DIGITS, (h, w, t, k, p, n))
    scale = 2**(k+3)
    pairs = set()
    for a in ((0,) if top else (0, 1)):
        q = 2*p + a
        if a and any((2**(h+k+1) - q) % r == 0 for r in HIGH):
            continue
        for b in ((1,) if bottom else (0, 1)):
            y = 2*n + b
            if q*q < scale*(y+1) and scale*y < (q+1)**2:
                pairs.add((q, y))
    return pairs


def search(t, L, s, heights=HEIGHTS, residues=(1, 3)):
    stats = Counter()
    ends = set()
    for h in heights:
        tops = {2, 3}
        for k in range(2, t):
            tops = {p for prev, bit in product(tops, (0, 1)) if high(h, k, p := 2*prev+bit)}
        for w in residues:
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
                    full = {(q, y) for q in (2*p, 2*p+1) if high(h, k+1, q)
                            for y in band(k+1, q) if y//2 == n and low(t, w, k+1, y)}
                    fast = forced_children(h, w, t, k, p, n)
                    check(full == fast, (h, w, t, k, p, n, full, fast))
                    children.update(full)
                states = children
            stats['bottom'] += len(states)
            for p, n in states:
                lift(t, w, h, L, n, s, stats)
    stats['ends'] = len(ends)
    stats['max end'] = max((endpoint_depth(t, k, n) for h, w, k, n in ends), default=0)
    return stats


def masks():
    # Test the 120 input residues directly at each cut.
    for t in range(34, 41):
        combined = 0
        for w, b in product((1, 3), (0, 1)):
            mask = sum(1 << ((n+2**t) % 120) for n in range(120)
                       if low(t, w, t-1, n+b))
            base = {1: 108938723484783862970664878080, 3: 6493253915595046458880}[w]
            check(mask == base >> b, (t, w, b, mask))
            combined |= mask
        check(combined == 153504574053254441046200393472, combined)


def check_phase():
    # At g=105 we have e=4*h+101. Enumerate h and the prime base of e
    # modulo 60. The two periods suffice for the conditions below.
    units = {p for p in range(60) if gcd(p, 60) == 1}
    squares = {p*p % 60 for p in units}
    phases = set()
    for h in range(1, 60, 4):
        e = 4*h + 101
        if gcd(h, 15) != 1 or e % 6 != 1 or e % 60 not in squares:
            continue
        # 27 <= u <= g-76, with u odd and delta = g-u-4.
        for u in range(27, 105-76+1, 2):
            t = (105-u-4)//2 + 3
            phases.add((h, e % 4, t))
    check(phases == {(17, 1, 39), (17, 1, 40)}, phases)
    print('At g=105, possible (h mod 60, e mod 4, t)', sorted(phases))


def main():
    check_phase()
    masks()
    check_prefixes()
    expected = {
        34: (3035, 11, 6, 5, 24, 0, 0, 2, 19),
        35: (3615, 189, 54, 32, 295, 0, 0, 3, 34),
        36: (3415, 117, 140, 6, 3078, 0, 0, 1, 11),
        37: (4642, 120, 74, 9, 1101, 0, 0, 3, 16),
        38: (6334, 39, 218, 21, 2746, 0, 0, 1, 9),
        39: (212, 5, 6, 1, 46, 0, 0, 1, 10),
        40: (174, 6, 8, 2, 201, 0, 0, 1, 7),
    }
    columns = ('start', 'early', 'bottom', 'no pair', 'visits', 'reached', 'A11', 'ends', 'max end')
    print('t', *columns, sep=' | ')
    check(HEIGHTS == (1, 13, 17, 29, 37, 41, 49, 53), HEIGHTS)
    check(all(pow(2, 60, p) == 1 for p in END if p != 17), END)
    check(all(pow(2, 2*h, 17) == 4 for h in HEIGHTS), HEIGHTS)
    for t in range(34, 41):
        if t == 39:
            print("Only h mod 60 = 17, e mod 4 = 1 below this line")
        if t <= 38:
            stats = search(t, 49 if t <= 35 else 22, 64)
        else:
            stats = search(t, 22, 64, (17,), (1,))
        row = tuple(stats[key] for key in columns)
        check(row == expected[t], (t, row))
        print(t, *row, sep=' | ')


if __name__ == '__main__':
    main()
