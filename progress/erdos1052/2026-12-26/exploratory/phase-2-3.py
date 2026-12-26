#!/usr/bin/env python3
"""Independent integer tests for the proposed (2,3) lower bound.

Run with Python 3. No external dependencies. See the accompanying .md for
the restricted hypotheses, the reductions to these tests and the Lean gap.
The integers here are candidate prefixes and suffixes under those reductions.
Successful exhaustion alone does not certify the reductions in Lean.
"""
from itertools import product


DIGITS = (0, 1, 3, 7)
SQUARE_PRIMES = (7, 11, 13, 31, 41)
HIGH = SQUARE_PRIMES + (61, 151)
LOW = (11, 13)
EXTENDED = LOW + (61,)
SQUARES = {p: {a * a % p for a in range(p)} for p in SQUARE_PRIMES}
HEIGHTS = range(1, 60, 4)
EXPONENTS = range(7, 60, 12)


def reject(condition, witness):
    if condition:
        raise AssertionError(witness)


def suffix(length, zeros):
    """Lift d-1 and Y when Y*d is -1 modulo 2^length."""
    pairs = {(0, 0)}
    visited = 1
    for i in range(1, length + 1):
        m = 1 << i
        path = set()
        for (a, b), c, f in product(pairs, (0, 1), (0, 1)):
            x, y = a + c * (m // 2), b + f * (m // 2)
            if i <= 3 and x:
                continue
            if ((x + 1) * y + 1) % m:
                continue
            if not any((x + m * r) % 15 == 0 for r in DIGITS):
                continue
            if not any((y + m * r) % 15 == 3 for r in DIGITS):
                continue
            path.add((x, y))
        pairs = path
        visited += len(pairs)
    reject(not pairs, ("unexpected empty suffix", length))
    reject(any(x % (1 << zeros) for x, _ in pairs), ("suffix", length, pairs))
    print(f"Through {length} bits, {visited} accepted pairs across levels, "
          f"{len(pairs)} at the last level. All force {zeros} trailing zeros.")


def endpoint(t, h, k, n):
    """The dor_scale cutoff and xanEnd, with e mod 4 equal to 3."""
    if k < 2 * t - 4 or k + t - 1 < 27 or (k + t - 1) % 4 != 3:
        return False
    if n % 2 or (k >= t + 2 and n % 8):
        return False
    discr = (n + 1)**2 + 2**(k + 2 * h) * (n + 1) - 2**(k + 3 - t)
    return all(discr % p in SQUARES[p] for p in SQUARE_PRIMES)


def small(t, h, e):
    """Actual t. Follow both prefix bits, with no assumed correlation."""
    current = [(2**(t - 1) + 1, 2**(t - 3))]
    visited = 0
    for i in range(125):
        k = t - 1 + i
        children = []
        for p, n in current:
            visited += 1
            if not p * p < 2**(k + 2) * (n + 1):
                continue
            if not 2**(k + 2) * n < (p + 1)**2:
                continue
            if (2**(k + 1) - 1 - p) % 15 not in DIGITS:
                continue
            if (n + 2**i * (2**t - 9)) % 15 not in DIGITS:
                continue
            if any((2**(h + k) - p) % z == 0 for z in HIGH):
                continue
            y = n + 2**i * (2**(t - 2 + 2 * h) - 2**e - 1)
            if any((y + 1) % z == 0 for z in LOW):
                continue
            reject(endpoint(t, h, k, n), ("endpoint", t, h, e, k, p, n))
            reject(i == 124, ("short walk", t, h, e, k, p, n))
            children.extend((2*p + a, 2*n + b) for a, b in product((0, 1), repeat=2))
        current = children
        if not current:
            return i, visited
    raise AssertionError("unfinished short walk")


def large(T, h, e):
    """T represents (t-2) mod 60. Follow r_i using spn_persist."""
    current = [1]
    visited = 0
    for i in range(52):
        children = []
        for r in current:
            visited += 1
            c = 2**(T + 1 + i) - 1 - r
            y = 2**(T + i) + r + 2**(i + 1) * (2**(T + 2*h) - 2**e - 1)
            if c % 15 not in DIGITS or y % 15 not in DIGITS:
                continue
            high = (2**h - 1) * 2**(T + 1 + i) - r
            if any(high % z == 0 for z in HIGH):
                continue
            if any((y + 1) % z == 0 for z in EXTENDED):
                continue
            reject(i == 51, ("long walk", T, h, e, i, r))
            children.extend((2*r, 2*r + 1))
        current = children
        if not current:
            return i, visited
    raise AssertionError("unfinished long walk")


def run():
    for p in HIGH + (15,):
        reject(pow(2, 60, p) != 1, ("period", p))
    for p in EXTENDED:
        reject({pow(2, i, p) for i in range(p - 1)} != set(range(1, p)),
               ("primitive root", p))
    suffix(21, 11)
    suffix(117, 59)
    for walk, phases in [(small, range(26, 120, 4)), (large, range(0, 60, 4))]:
        rows = [walk(t, h, e) for t, h, e in product(phases, HEIGHTS, EXPONENTS)]
        print(f"{walk.__name__} test exhausted {len(rows)} starts and "
              f"{sum(v for _, v in rows)} nodes. Last rejection at step "
              f"{max(i for i, _ in rows)}.")


if __name__ == "__main__":
    run()
