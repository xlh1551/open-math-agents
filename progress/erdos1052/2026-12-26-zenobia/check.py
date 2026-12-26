#!/usr/bin/env python3
"""Independent integer checks of gap 54 and the two suffix tests."""
from itertools import product
from math import gcd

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


def search(t):
    starts = 0
    last = live = 0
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
        for k in range(t-1, t+61):
            following = set()
            for p, n in states:
                if k == t+6 and p == 1 << k:
                    continue
                if k == t+10 and n % 2048 == 0:
                    N = n // 2048
                    hits.add((h, w, N))
                    continue
                if endpoint(t, h, w, k, n):
                    ends.add((t, h, w, k, n, p))
                live += 1
                last = max(last, k)
                check(k < t-1+61, ('reached limit', t, k, p, n))
                for q in (2*p, 2*p+1):
                    if high(h, k+1, q):
                        following.update((q, b) for b in band(k+1, q)
                                         if b//2 == n and low(t, w, k+1, b))
            states = following
            if not states:
                break
    return starts, live, last, hits, ends


def main():
    check(HEIGHTS == (1, 13, 17, 29, 37, 41, 49, 53), HEIGHTS)
    check(all(pow(2, 60, p) == 1 for p in END if p != 17), END)
    check(all(pow(2, 2*h, 17) == 4 for h in HEIGHTS), HEIGHTS)
    t = 30
    starts, live, last, hits, ends = search(t)
    counts = (starts, live, last, len(hits), len(ends))
    print("Starts, live nodes, last live depth, quotient cases, endpoints", counts)
    check(counts == (1381, 8609, 89, 6, 2), counts)
    for h, w, N in sorted(hits):
        # Take e modulo 12 directly, and use the full exponent 2*h+t-2.
        e, = [a for a in range(12) if a % 6 == 1 and a % 4 == w]
        depths = {D: quotient_depth(N, D) for D in range(13)
                  if (D*(2**(2*h+t-2)+N) - (2**e+1)) % 13 == 0}
        print("h mod 60, e mod 4, N", (h, w, N), "d mod 13 to failure depth", depths)
    for _, h, w, k, n, p in sorted(ends):
        print("Endpoint h, w, k, q-1, p", (h, w, k, n, p),
              "fails by depth", endpoint_depth(t, k, n))


if __name__ == '__main__':
    main()
