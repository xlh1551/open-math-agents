#!/usr/bin/env python3
"""Check the 65-bit suffix implication by lifting only d-1."""
from math import gcd, prod

DIGITS = {0, 1, 3, 7}
AVOID = (11, 13, 17)
DIVISORS = (11, 13, 19)


def check(ok, witness):
    if not ok:
        raise AssertionError(witness)


def suffixes(depth):
    states = {0}
    for i in range(1, depth+1):
        M = 2**i
        inv = pow(M, -1, 15)
        children = set()
        for parent in states:
            for a in ([0] if i <= 3 else [parent, parent+M//2]):
                # The product congruence determines the second suffix uniquely.
                y = (-pow(a+1, -1, M)) % M
                if (-a*inv) % 15 in DIGITS and (-y*inv) % 15 in DIGITS:
                    children.add(a)
        states = children
    return states


def blocked(a, depth, p):
    # Excluded values of d mod p, including the shift by one.
    residues = {(a % (1 << i) + 1 - (1 << i)) % p for i in range(depth+1)}
    return len(residues) == p


def main():
    depth = 65
    raw = suffixes(depth)
    live = []
    for a in sorted(raw):
        blockers = [p for p in AVOID if blocked(a, depth, p)]
        if blockers:
            print("Excluded", hex(a), "by", blockers)
        else:
            live.append(a)
    check((len(raw), len(live)) == (23, 13), (raw, live))
    check(all(a % 2**24 == 0 for a in live), live)
    check(any(a % 2**25 != 0 for a in live), live)
    print(len(raw), "suffixes before avoidance,", len(live), "after. Minimum trailing zeros 24.")
    for p in DIVISORS:
        check(p-2 <= 24, p)
        check({pow(2, i, p) for i in range(p-1)} == set(range(1, p)), p)
        check(gcd(p, 2) == 1, p)
    check(prod(DIVISORS) == 2717, DIVISORS)
    print("Powers of two cover every nonzero residue for", DIVISORS)


if __name__ == "__main__":
    main()
