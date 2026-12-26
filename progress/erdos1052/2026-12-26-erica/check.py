#!/usr/bin/env python3
"""Forward enumeration of the high word and exact lifts without pruning hints."""
from collections import Counter
from itertools import product

DIGITS = {0, 1, 3, 7}
# (t mod 4, e mod 4), word length, lift depth, starts, first excluding prime counts
ROWS = [
    ((3, 3), 10, 66, 20, {11: 2, 17: 2}),
    ((3, 3), 14, 130, 75, {11: 8, 17: 6}),
    ((0, 1), 31, 59, 16492, {}),
    ((0, 1), 35, 52, 59863, {7: 340, 11: 172}),
    ((3, 1), 22, 122, 657, {7: 6567, 11: 2946, 13: 127, 17: 49}),
]


def check(condition, witness):
    if not condition:
        raise AssertionError(witness)


def triples(t, e):
    # Solve the three initial congruences independently of the Lean branches.
    return {(r, c, b) for r, c, b in product(range(15), repeat=3)
            if (c == 0 or b == 0)
            and (c+r+1-2**((t-1) % 4)) % 15 == 0
            and (b+2*(2**e+1)-9*2**((t-2) % 4)-r) % 15 == 0}


def starts(w, residues):
    words = [0]
    for j in range(1, w+1):
        words = [v for u in words for v in (2*u, 2*u+1)
                 if (2**j-1-v) % 15 in DIGITS]
    return [(r, b, 0, 0) for r in words if r for rho, c, b in residues
            if r % 15 == rho and (2**w-1-r) % 15 == c]


def extend(states, i):
    bit = 1 << (i-1)
    M = 2*bit
    inv = pow(M, -1, 15)
    for r, target, a, b in states:
        for x in (a, a+bit):
            if x % 8 or -x*inv % 15 not in DIGITS:
                continue
            # Only one choice for the next bit of b since x+1 is odd.
            y = b + (((x+1)*(r-b)-2) & bit)
            check(((x+1)*(r-y)-2) % M == 0, (i, x, r, y))
            if (target-y)*inv % 15 in DIGITS:
                yield r, target, x, y


def excluded(a, s, p):
    # Each shift of d-1 forbids a residue of d-1 modulo p.
    residues = set()
    for i in range(s+1):
        M = 1 << i
        residues.add((a % M-M) % p)
        if len(residues) == p:
            return True
    return False


def verify(phase, w, s, count, expected):
    residues = triples(*phase)
    check((phase[0]-1-w) % 4 == 0, (phase, w))
    states = starts(w, residues)
    check(len(states) == count, (w, len(states)))
    for i in range(1, s+1):
        states = list(extend(states, i))
    killed = Counter()
    for r, _, a, _ in states:
        for p in expected:
            if excluded(a, s, p):
                killed[p] += 1
                break
        else:
            raise AssertionError((w, r, a))
    check(killed == expected and sum(killed.values()) == len(states), killed)
    print(phase, "w", w, "s", s, "starts", count, "leaves", len(states),
          "excluded", sorted(killed.items()), "remaining 0")


if __name__ == "__main__":
    for row in ROWS:
        verify(*row)
