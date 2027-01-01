"""Cross-check the finite j=1 arithmetic of Aster53.

The optional ember-next path preserves the release interface. The
calculations require no release files.
"""
from collections import Counter
from math import isqrt
import sys


LEVELS = {11: 12, 17: 9, 19: 13, 53: 18, 79: 12}
INITIAL_PERIODS = {11: 5, 17: 1, 19: 9, 53: 13, 79: 39}
CUTOFF = 2**18


def main():
    if not __debug__ or len(sys.argv) > 2:
        raise SystemExit("Usage: python3 -B check.py [ember-next] (assertions enabled)")

    for p, period in INITIAL_PERIODS.items():
        assert p > 2 and all(p % d for d in range(2, isqrt(p) + 1))
        assert period % 2 == 1 and (p - 1) % period == 0
        quotient = (p - 1) // period
        assert quotient & (quotient - 1) == 0

    same_base = 0
    period_checks = 0
    tested, kept = Counter(), Counter()
    for base, low in LEVELS.items():
        for level in range(low, 28):
            for prime, initial in INITIAL_PERIODS.items():
                x = pow(base, 2**level, prime**7)
                if base == prime:
                    assert x % prime == 0 and 2 % prime != 0
                    same_base += 1
                    continue

                period, rows = 1, [0]
                for exponent in range(1, 8):
                    step = initial if exponent == 1 else prime
                    modulus = prime**exponent
                    next_period = period * step
                    assert 0 < next_period < 2**64
                    assert pow(x, next_period, modulus) == 1 % modulus
                    period_checks += 1

                    next_rows = []
                    for row in rows:
                        assert 0 <= row < period
                        for digit in range(step):
                            candidate = row + period * digit
                            if candidate >= CUTOFF:
                                break
                            assert candidate < next_period
                            tested[exponent] += 1
                            if (pow(x, candidate, modulus) + x + 2) % modulus == 0:
                                next_rows.append(candidate)
                    kept[exponent] += len(next_rows)
                    period, rows = next_period, next_rows
                assert not rows, (base, level, prime)

    assert same_base == 76 and period_checks == 2128
    assert dict(tested) == {1: 4104, 2: 3463, 3: 3463, 4: 730, 5: 390, 6: 108, 7: 10}
    assert dict(kept) == {1: 85, 2: 85, 3: 85, 4: 45, 5: 35, 6: 10, 7: 0}
    print("Initial periods by support prime:", INITIAL_PERIODS)
    print("Same-base exclusions and period checks:", same_base, period_checks)
    print("Representatives tested by modulus exponent:", dict(tested))
    print("Representatives retained by modulus exponent:", dict(kept))
    print("Total representative tests:", sum(tested.values()))


if __name__ == "__main__":
    main()
