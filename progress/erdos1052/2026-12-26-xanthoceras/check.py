#!/usr/bin/env python3
"""Independent integer checks of the two candidate gaps and the six suffix tests."""
from itertools import product
from math import gcd

DIGITS = {0, 1, 3, 7}
HIGH = (7, 11, 13, 31, 41)
END = HIGH + (17, 61, 331)
SQUARES = {p: {x * x % p for x in range(p)} for p in END}
HEIGHTS = tuple(h for h in range(1, 60, 4) if gcd(h, 15) == 1)
CASES = {
    25: (452, 47, {4596736, 9634816, 9641401, 12845056, 16516096}),
    26: (736, 84, {19572080}),
}
DEPTHS = {4596736: 14, 9634816: 35, 9641401: 16,
          12845056: 58, 16516096: 22, 19572080: 9}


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


def search(t):
    start_count = 0
    last = 0
    hits = set()
    a = t // 2
    for h in HEIGHTS:
        tops = {2, 3}
        for k in range(2, t):
            tops = {p for prev, b in product(tops, (0, 1))
                    if high(h, k, p := 2*prev+b)}
        # Cut at t-1 using the excluded equality and Ruellia's strict upper bound.
        tops = {p for p in tops if 2**(t-1) < p < 2**t-2**(t-1-a)}
        for w in (1, 3):
            states = {(p, n) for p in tops for n in band(t-1, p)
                      if low(t, w, t-1, n)}
            start_count += len(states)
            for k in range(t-1, t+60):
                children = set()
                for p, n in states:
                    if k == t+10 and n % 2048 == 0:
                        hits.add(n // 2048)
                        continue
                    check(not endpoint(t, h, w, k, n), ("endpoint", t, h, w, k, p, n))
                    last = max(last, k)
                    check(k < t-1+60, ("length", t, h, w, k, p, n))
                    for child in (2*p, 2*p+1):
                        if high(h, k+1, child):
                            children.update((child, m) for m in band(k+1, child)
                                            if m // 2 == n and low(t, w, k+1, m))
                states = children
                if not states:
                    break
    return start_count, last, hits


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


def main():
    check(HEIGHTS == (1, 13, 17, 29, 37, 41, 49, 53), HEIGHTS)
    check(all(pow(2, 60, p) == 1 for p in END if p != 17), END)
    check(all(pow(2, 2*h, 17) == 4 for h in HEIGHTS), HEIGHTS)
    all_hits = set()
    for t, expected in CASES.items():
        count, last, hits = search(t)
        check((count, last, hits) == expected, (t, count, last, hits))
        all_hits.update(hits)
        print(f"Gap {2*t-6}, t={t}, {count} starts, last live depth {last}, no endpoint.")
        print("Quotients at depth t+10", sorted(hits))
    check(all_hits == set(DEPTHS), all_hits)
    for N in sorted(all_hits):
        depth = max(clear(N, D) for D in range(11))
        check(depth == DEPTHS[N], (N, depth))
        print(f"N={N}, all 11 residues excluded by depth {depth}.")


if __name__ == "__main__":
    main()
