"""Check the finite j=2,3 arithmetic of Astilbe53.

The optional ember-next path preserves the common release interface.
No files are needed from that path.
"""
from collections import Counter
from math import isqrt
import sys


LEVELS = {11: 12, 17: 9, 19: 13, 53: 18, 79: 12}
WEIGHTS = {11: 3542, 17: 4185, 19: 4349, 53: 5865, 79: 6455}
HEIGHT = 511705088 * 1024


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def main():
    if not __debug__ or len(sys.argv) > 2:
        raise SystemExit("Usage: python3 -B check.py [ember-next] (assertions enabled)")

    assert all(is_prime(s) for s in LEVELS)
    assert all((s**1024).bit_length() - 1 == WEIGHTS[s] for s in LEVELS)
    odd_primes = [k for k in range(3, 64, 2) if is_prime(k)]
    triples = Counter({s: 0 for s in LEVELS})
    tested = Counter({2: 0, 3: 0})
    for s, low in LEVELS.items():
        for t in range(low, 28):
            for k in odd_primes:
                if WEIGHTS[s] * 2**t * k**3 > HEIGHT:
                    continue
                triples[s] += 1
                for p in LEVELS:
                    modulus = p**7
                    x = pow(s, 2**t, modulus)
                    low_power = pow(x, k, modulus)
                    for j in (2, 3):
                        high_power = pow(low_power, k, modulus)
                        assert (high_power + low_power + 2) % modulus != 0, (s, t, k, p, j)
                        tested[j] += 1
                        low_power = high_power

    assert sum(triples.values()) == 213
    assert tested == {2: 1065, 3: 1065}
    counting = [(3**r, 1 + 4*r) for r in range(3)]
    assert all(left <= right for left, right in counting)
    print("Height-admissible triples by base:", dict(triples))
    print("Total height-admissible triples:", sum(triples.values()))
    print("Residue checks by j:", dict(tested))
    print("Total residue checks:", sum(tested.values()))
    print("Counting inequality sides for r = 0, 1, 2:", counting)


if __name__ == "__main__":
    main()
