#!/usr/bin/env python3
"""Independent finite checks for Betula. Enumerate full words before testing prefixes."""
from itertools import product
from math import gcd, prod

HIGH = (7, 11, 13, 31, 41)
LOW = (11, 13)
HEIGHTS = tuple(x for x in range(1, 60, 4) if gcd(x, 15) == 1)
WORDS = [sum(15 << (4*i) for i in range(8) if mask >> i & 1)
         for mask in range(128, 256)]


def check(ok, witness):
    if not ok:
        raise AssertionError(witness)


def paired():
    # Use positive representatives with two extra periods for t.
    # For each complete 32-bit word, build the high prefix as one integer.
    hm, lm = prod(HIGH), prod(LOW)
    check(pow(2, 60, hm) == pow(2, 60, lm) == 1, (hm, lm))
    check(len(set(WORDS)) == 128 and len(HEIGHTS) == 8, "index sets")
    kept = set()
    for t, h in product(range(120, 180), HEIGHTS):
        for a in range(t, t+6):
            if a % 4 or t % 4 not in (0, 3):
                continue
            prefix = (2**h-1) << a
            good = [r for r in WORDS
                    if all(gcd((prefix << i) - (r >> (32-i)), hm) == 1
                           for i in range(1, 33))]
            if not good:
                continue
            b = a + 2 - t
            for e in range(1, 60, 6):
                if (t % 4, e % 4) not in ((0, 1), (3, 3)):
                    continue
                y = (2**(2*h+t-2) + 2**(t-3) - 2**e - 1) % lm
                for r in good:
                    word = (y << (b+32)) + r
                    if all(gcd((word >> j)+1, lm) == 1 for j in range(b+33)):
                        kept.add((t % 60, h, e, a-t, r))
    check(len(kept) == 13 and len({w[:4] for w in kept}) == 11, kept)
    for w in sorted(kept):
        t, h, e, s, r = w
        if r >> 8 == 15 << 20:
            check(s == 5 or (s == 0 and t % 6 == 4 and h % 6 == 1), w)
        else:
            check((t, h, s) == (59, 1, 1) and e in (7, 31, 43)
                  and r >> 4 == 2**28-1, w)
        print("t, h, e modulo 60 and a-t", w[:4], "word", hex(r))


def zero_run():
    # The 20-bit zero run forces the preceding prefix to vanish modulo 19.
    check({pow(2, i, 19) for i in range(18)} == set(range(1, 19)), "order")
    check([y for y in range(19) if (2**11*y+15) % 19 == 0] == [18], "a=t+5")
    tested = 0
    for t, h, e in product(range(22, 40, 6), range(1, 18, 6), range(1, 18, 6)):
        y = 2**(2*h+t-2) + 2**(t-3) - 2**e - 1
        check((2**6*y+15) % 19, (t, h, e))
        tested += 1
    print("The zero run fails for a=t+5 and all", tested, "exponent triples for a=t.")


def ones():
    # Check the combined period directly, independently of the two Lean tables.
    primes = (19, 29, 127)
    modulus = prod(primes)
    check(pow(2, 1260, modulus) == 1, "combined period")
    phases = []
    for a, h in product(range(0, 1260, 60), range(1, 1260, 60)):
        start = (2**h - 1)*2**a - 1
        if all(gcd((start << i)+1, modulus) == 1 for i in range(1, 28)):
            phases.append((a, h))
    check(phases == [(0, 1)], phases)
    print("Possible (a,h) modulo 1260", phases)
    check(2*1260+1259+11 == 3790, "log bound")


def gains():
    # The depth differences repeat every 1260. Use one period starting at 68.
    for t in range(68, 68+1260):
        if t % 4 not in (0, 3):
            continue
        previous = 4*((t+5)//4)+1
        regular = max(k for k in range(t-4, t) if k % 4 == 1)
        check(2**(previous-regular) == 256, t)
        if t % 1260 == 1259:
            check(2**(previous-(t+2)) == 16, t)
    print("Factors in the lower bound on beta minus one are 256 and 16.")


if __name__ == "__main__":
    paired()
    zero_run()
    ones()
    gains()
