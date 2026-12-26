#!/usr/bin/env python3
"""Independent residue enumeration and sample checks of the square bounds."""
from itertools import product

DIGITS = {0, 1, 3, 7}


def check(condition, witness):
    if not condition:
        raise AssertionError(witness)


def legal(i, b):
    return (b % 15 in DIGITS and (2**i-b-1) % 15 in DIGITS
            and (b+1) % 31 and (2**i-b) % 7 and (7*2**i-b) % 13)


def words():
    valid = [(d, y) for d, y in product(range(7), repeat=2)
             if d*(1-y) % 7 == 3
             and all((d-1+2**i) % 7 and (2**i*y+1) % 7 for i in range(3))]
    check(valid == [(3, 0)], valid)
    ys = {(2**11+2**8-2**e-1) % 13 for e in (7, 31, 43)}
    check(ys == {4}, ys)
    check(all(pow(2, 12, p) == 1 for p in (7, 13, 15)), "period")
    print("Allowed d, Y modulo 7", valid, "and Y modulo 13", sorted(ys))
    phases = [j for j in range(12) if legal(j+1, 1)]
    check(phases == [4], phases)
    print("Possible phase before the first nonzero bit", phases)
    # Enumerate every full word at each length, with the leading bit set.
    counts = []
    for length in range(1, 8):
        survivors = [w for w in range(2**(length-1), 2**length)
                     if all(legal(4+r, w >> (length-r)) for r in range(1, length+1))]
        counts.append(len(survivors))
    check(counts[-1] == 0 and counts[-2] > 0, counts)
    print("Surviving words for lengths 1 to 7", counts)


def samples():
    cases = 0
    for a in (4, 12, 60, 1260, 2520):
        A = 1 << a
        B, M = 2*A*A+2*A-1, A*A+2*A
        check(B*B+4*A == 4*A*A*M+1, a)
        for i in range(a+1):
            L = 1 << i
            scale = 4*A*A*L
            check(scale*(L*M-1) <= (L*B)**2 < scale*L*M < (L*B+1)**2, (a, i))
            check((L*M-1) % 2 == 1, (a, i))
            cases += 1
    check(min(r for r in range(26, 33) if r % 4 == 1) == 29, "endpoint")
    check(3*1260+29+1259+11 == 5079, "exponent")
    print(cases, "sample square intervals checked. Minimum log bound 5079.")


if __name__ == "__main__":
    words()
    samples()
