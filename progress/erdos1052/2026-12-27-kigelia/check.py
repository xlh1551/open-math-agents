#!/usr/bin/env python3
"""Recompute the Kigelia residue tests using integer arithmetic alone."""
from functools import lru_cache
from math import isqrt
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
M = 8192
LOW, HIGH = 4096, 1024
ROWS = [
    (24, 1, 0, 0, 2012),
    (26, 3, 0, 0, 1976),
    (28, 6, 0, 1, 1907),
    (30, 12, 0, 3, 1771),
    (32, 24, 0, 6, 1538),
    (34, 48, 0, 12, 1081),
    (36, 96, 0, 24, 521),
    (38, 193, 1, 48, 90),
    (40, 386, 12, 96, 2),
]


def check(ok, witness):
    if not ok:
        raise AssertionError(witness)


def digit_test(a):
    for i in range(14):
        m = 1 << i
        if not any((a % m + m*d) % 15 == 0 for d in (0, 1, 3, 7)):
            return False
    return True


@lru_cache(None)
def suffixes(n):
    """Read from the low end, appending 0 or 1111 with a truncated final block."""
    if n == 0:
        return {0}
    zero = {2*x for x in suffixes(n-1)}
    one = {16*x+15 for x in suffixes(n-4)} if n >= 4 else {(1 << n)-1}
    return zero | one


def check_source(name, values):
    mask = (ROOT/'KigeliaMask.lean').read_text()
    test = (ROOT/'KigeliaTest.lean').read_text()
    seq = re.search(r'def kgl'+name+r' : List ℕ :=\s*\[([0-9,\s]+)\]', mask)
    packed = re.search(r'def kgl'+name+r'Bits : ℕ := (0x[0-9a-f]+)', test)
    check(seq and list(map(int, seq[1].split(','))) == sorted(values), name)
    check(packed and int(packed[1], 16) == sum(1 << i for i in values), name)


def masks():
    words = {a for a in range(0, M, 8) if digit_test(a)}
    check(words == {8*x for x in suffixes(10)}, 'suffix generation')
    lower = {z for z in range(LOW) if pow(3+30*z, -1, M)-1 in words}
    upper = {z for z in range(HIGH) if 120*z % M in words}
    check(len(words) == len(lower) == len(upper) == 36, 'size')
    check({pow(3+30*z, -1, M)-1 for z in lower} == words, 'lower coverage')
    check({120*z % M for z in upper} == words, 'upper coverage')
    check(all(z % 2 for z in lower), 'parity')
    check_source('Low', lower)
    check_source('High', upper)
    print('Allowed suffixes, lower residues, upper residues', len(words), len(lower), len(upper))
    return lower, upper


def first_hit(p, mask, mod):
    """Pull back a list by multiplication by an odd number, skipping multiplier 0."""
    inv = pow(p, -1, mod)
    return min((inv*z-1) % mod + 1 for z in mask)


def run():
    lower, upper = masks()
    limits = {p: (first_hit(p, lower, LOW), first_hit(-p, lower, LOW),
                  first_hit(p, upper, HIGH)) for p in range(1, LOW, 2)}
    print('Width | lower + | lower - | upper | odd classes passing | odd classes left')
    cleared = {}
    for width, a, b, c, count in ROWS:
        t = width - 1
        power = 1 << (t-12)
        negative = 1 << max(0, 3*t-100)
        check((isqrt(power)//30, isqrt(negative)//30, isqrt(power)//120) == (a, b, c), width)
        # Multipliers found by inverting each p versus direct enumeration as in Lean.
        inverse = {p for p, (x, y, z) in limits.items()
                   if (30*x)**2 > power and (30*y)**2 > negative and (120*z)**2 > power}
        direct = {p for p in limits
                  if all(p*w % LOW not in lower for w in range(1, a+1))
                  and all(-p*w % LOW not in lower for w in range(1, b+1))
                  and all(p*w % HIGH not in upper for w in range(1, c+1))}
        check(inverse == direct and len(direct) == count, width)
        if cleared:
            check(direct < cleared[width-2], 'nested tests')
        cleared[width] = direct
        print(width, a, b, c, count, len(limits)-count, sep=' | ')
    check(cleared[40] == {1359, 3071}, 'last pair')
    for width, modulus, residue in [
        (28, 16, 7), (30, 32, 31), (32, 64, 25), (34, 256, 45),
        (36, 512, 47), (36, 512, 383), (38, 2048, 15),
        (40, 4096, 1359), (40, 4096, 3071)
    ]:
        check(set(range(residue, LOW, modulus)) <= cleared[width], (width, modulus, residue))
    print('Nine projected examples passed. Width 40 residues', sorted(cleared[40]))


if __name__ == '__main__':
    run()
