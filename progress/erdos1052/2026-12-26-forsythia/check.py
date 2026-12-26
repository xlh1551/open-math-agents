#!/usr/bin/env python3
"""Check each possible position of the extra bit separately, without the Lean selector."""
from functools import lru_cache

DIGITS = {0, 1, 3, 7}
W = 14


def check(condition, witness):
    if not condition:
        raise AssertionError(witness)


def words(rho, c):
    # Build every candidate high word forwards before lifting A.
    return [r for r in range(1, 1 << W) if r % 15 == rho and (2**W-1-r) % 15 == c
            and all((2**j-1-(r >> (W-j))) % 15 in DIGITS for j in range(1, W+1))]


@lru_cache(maxsize=None)
def forbidden(i, a):
    for p in (7, 11, 13, 17):
        excluded = {(a % (1 << j)-(1 << j)) % p for j in range(i+1)}
        if len(excluded) == p:
            return True
    return False


def check_position(rs, y, depth, pos):
    # None means that the extra bit is beyond the last inspected index.
    pad = 0 if pos is None else 1 << pos
    states = [(pad+r, 0) for r in rs]
    for i in range(1, depth+1):
        M = 1 << i
        inv = pow(M, -1, 15)
        children = []
        for N, a in states:
            for x in (a, a+M//2):
                if x % 8 or -x*inv % 15 not in DIGITS:
                    continue
                b = (N-2*pow(x+1, -1, M)) % M
                if (y-b)*inv % 15 not in DIGITS:
                    continue
                if not forbidden(i, x):
                    children.append((N, x))
        states = children
        if not states:
            return i
    raise AssertionError((pos, states[:2]))


def run(rho, c, y, depth):
    rs = words(rho, c)
    check(len(rs) > 0, (rho, c))
    positions = [None, *range(69, depth, 4)]
    stops = [check_position(rs, y, depth, p) for p in positions]
    print((rho, c, y), "starting words", len(rs), "positions including absent",
          len(stops), "latest exclusion depth", max(stops), "survivors 0")


if __name__ == "__main__":
    run(0, 3, 0, 134)
    run(3, 0, 3, 134)
    run(3, 0, 0, 130)
