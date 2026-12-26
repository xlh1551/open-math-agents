#!/usr/bin/env python3
"""Independent integer checks of gaps 48, 50 and 52."""
from itertools import product
from math import gcd

DIGITS = {0, 1, 3, 7}
HIGH = (7, 11, 13, 31, 41)
END = HIGH + (17, 61, 331)
SQUARES = {p: {x * x % p for x in range(p)} for p in END}
HEIGHTS = tuple(h for h in range(1, 60, 4) if gcd(h, 15) == 1)
ORDINARY = {
    16777240, 16900321, 18412681, 18800896, 38576521, 38950081, 39137536,
    39144160, 51423241, 51854401, 52070656, 58997761, 59228416, 63218401,
    65141041, 66113161, 66601921, 66846976, 33751328, 35751968, 36773888,
    37601792, 75595808, 77078528, 78275072, 102760448, 104141312, 104487968,
    118456832, 118826528, 125960192, 126341408, 130185248, 132128768, 133693952,
    134086688, 67502656, 71503936, 71571601, 73547776, 151191616, 154157056,
    205520896, 208975936, 237653056, 252682816, 260370496, 264257536, 268173376,
    268304401, 268402696,
}
exceptional = {62980096: (5, 29), 67092481: (10, 2)}
rows = {27: (803, 115, 18, 58), 28: (752, 115, 18, 53), 29: (913, 65, 15, 72)}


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


def clear(N, D):
    # Lift A alone and compute the unique residue of Y from the inverse of A+1.
    states = {0}
    for i in range(1, 83):
        M = 2**i
        inv = pow(M, -1, 15)
        next_states = set()
        for prev in states:
            for a in ([0] if i <= 3 else [prev, prev+M//2]):
                y = (N - pow(a+1, -1, M)) % M
                if any((-v*inv) % 15 not in DIGITS for v in (a, y)):
                    continue
                if (M-y) % 11 and (M-y) % 13 and (M-1-a+D) % 11:
                    next_states.add(a)
        if not next_states:
            return i
        states = next_states
    raise AssertionError(("suffix", N, D, states))


def search(t):
    starts = 0
    last = 0
    hits = set()
    ends = set()
    for h, w in product(HEIGHTS, (1, 3)):
        tops = {2, 3}
        for k in range(2, t):
            tops = {p for prev, bit in product(tops, (0, 1))
                    if high(h, k, p := 2*prev+bit)}
        # Equality at the lower cut is now allowed.
        states = {(p, n) for p in tops if p < (1 << t) - (1 << (t-1-t//2))
                  for n in band(t-1, p) if low(t, w, t-1, n)}
        starts += len(states)
        for k in range(t-1, t+90):
            following = set()
            for p, n in states:
                if k == t+6 and p == 1 << k:
                    continue
                if k == t+10 and n % 2048 == 0:
                    N = n // 2048
                    if N in exceptional:
                        check(t == 27 and h % 12 == 1 and w == 3, (N, h, w, t))
                    hits.add(N)
                    continue
                if endpoint(t, h, w, k, n):
                    ends.add((t, h, w, k, n, p))
                last = max(last, k)
                check(k < t-1+90, ('reached limit', t, k, p, n))
                for q in (2*p, 2*p+1):
                    if high(h, k+1, q):
                        following.update((q, b) for b in band(k+1, q)
                                         if b//2 == n and low(t, w, k+1, b))
            states = following
            if not states:
                break
    return starts, last, hits, ends


def test_endpoint(ends):
    check(len(ends) == 2, ends)
    check({row[:-1] for row in ends} == {(27, 37, 3, 29, 528905288)}, ends)
    possible = [a for a in range(0, 256, 8)
                if (a % 32 + 1)*(32 + 528905288//8 - a//8) % 32 == 1]
    check(possible == [64], possible)
    check(not any((64+256*v) % 15 == 0 for v in DIGITS), 'forbidden prefix')
    print("Endpoint", sorted(ends), "fails the eight-bit test")


def test_exception(N):
    # e = 7 and x+1 = 3 modulo 12 in the exceptional cases.
    D = 12 * pow((N + 8) % 13, -1, 13) % 13
    check(D == exceptional[N][0], (N, D))
    pairs = {(0, 0)}
    for i in range(1, 83):
        M = 1 << i
        candidates = set()
        for (a, y), u, v in product(pairs, (0, 1), (0, 1)):
            A, Y = a + u*(M//2), y + v*(M//2)
            if A % min(M, 8) or (A+1)*(M+N-Y) % M != 1:
                continue
            if not all(any((z+M*b) % 15 == 0 for b in DIGITS) for z in (A, Y)):
                continue
            if (M-Y) % 11 and (M-Y) % 13 and (M-1-A+D) % 13:
                candidates.add((A,Y))
        if not candidates:
            check(i == exceptional[N][1], (N, D, i))
            print("Exceptional N", N, "d modulo 13", D, "fails by depth", i)
            return
        pairs = candidates
    raise AssertionError((N, D, pairs))


def main():
    check(HEIGHTS == (1, 13, 17, 29, 37, 41, 49, 53), HEIGHTS)
    check(all(pow(2, 60, p) == 1 for p in END if p != 17), END)
    check(all(pow(2, 2*h, 17) == 4 for h in HEIGHTS), HEIGHTS)
    all_ordinary = set()
    all_ends = set()
    special = set()
    for t, expected in rows.items():
        starts, last, hits, ends = search(t)
        all_ends.update(ends)
        special.update(hits & exceptional.keys())
        ordinary = sorted(hits - exceptional.keys())
        all_ordinary.update(ordinary)
        depths = {N: max(clear(N, D) for D in range(11)) for N in ordinary}
        result = starts, last, len(ordinary), max(depths.values())
        check(result == expected, (t, result, expected))
        print("t", t, "starts, last depth, ordinary count, max suffix depth", result)
        print("Ordinary quotients with depths", depths)
    check(all_ordinary == ORDINARY, all_ordinary ^ ORDINARY)
    check(special == set(exceptional), special)
    test_endpoint(all_ends)
    for N in exceptional:
        test_exception(N)


if __name__ == '__main__':
    main()
