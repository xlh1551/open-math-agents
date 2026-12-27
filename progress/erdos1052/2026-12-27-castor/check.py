"""Independent checks for the forced entries, ratio and three searches."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import prod, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

CUTOFF = 2**50
Q = CUTOFF + 1
START = (7, 157, 41761)


def prices(t):
    labels = (11, 17, 19, t, 79)
    for triple in combinations_with_replacement(labels, 3):
        if any(p % 3 == 2 for p in triple):
            M = prod(triple)
            yield M, M.bit_length()


def v2(x):
    assert x > 0
    return (x & -x).bit_length() - 1


def ratio(entries):
    return prod(Fraction(x+1, x) for x in entries)


assert 17**4 + 1 == 2*41761 and 41762 % (7*157) == 0
assert 11**2 + 1 == 2*61 and 62 == 2*31
assert all(all(p % k for k in range(2, isqrt(p)+1)) for p in START + (31,61))
assert 17**4 < 17**12 < CUTOFF <= 17**20
assert sum(v2(p+1) for p in START) == 5
removed = START + (31, 61, 17**4, 11**2)
assert sum(v2(x+1) for x in removed) == 13
assert [pair for t in (41,53) for pair in prices(t) if pair[1] >= 13+6] == [(330773,19)]
upper = Fraction(330773, 2**19) * ratio(removed)
assert upper < Fraction(4,5) < 1-Fraction(6,Q)
print("Upper bound with seven removed entries", upper)


def explore(t, exponent):
    support = (11, 17, 19, t, 79)
    entries = START + ((17**exponent,) if exponent else ())
    bases = START + ((17,) if exponent else ())
    reserve = 8 if exponent else 9
    counters = Counter()

    def visit(prefix):
        # Reconstruct the true ratio, the remaining budget and the
        # actual number of reserved terms, without the checker's offset.
        counters["prefixes"] += 1
        assert len(prefix) < 12
        existing = entries + prefix
        remaining = m - sum(v2(x+1) for x in existing) - reserve
        R = Fraction(M, 2**m)*ratio(existing)
        if R >= 1 or remaining < 0:
            return
        gap = 1-R-Fraction(19,Q)
        if gap <= 0:
            counters["unresolved"] += 1
            return
        # The next prime q satisfies q >= R/(1-R) and
        # q+1 <= remaining/gap. Work in exact fractions.
        last = prefix[-1] if prefix else 30
        lower = max(last+1, -(-R//(1-R)))
        cap = min(CUTOFF, remaining//gap)
        if lower >= cap:
            return
        factors = [1]
        for p in bases + prefix:
            factors += [z*p for z in factors if 2*z*p <= cap]
        for p in support:
            old = factors[:]
            u = p
            while u*2 <= cap:
                factors.extend(z*u for z in old if z*u*2 <= cap)
                u *= p
        # Preserve multiplicities, e.g. 17 may occur in both lists.
        for z in factors:
            for i in range(1, remaining+1):
                y = z << i
                if y > cap:
                    break
                counters["shifts"] += 1
                q = y-1
                if q < lower or q % 6 != 1 or q in support:
                    continue
                if any(q > p and q % p == 0 for p in range(5,114,2)):
                    continue
                assert q > last and R*y <= q and gap*y <= remaining
                visit(prefix+(q,))

    starts = list(prices(t))
    assert len(starts) == len(set(starts)) == 31
    for M, m in starts:
        visit(())
    print("Support", t, "exponent", exponent or ">=20", "prefixes", counters["prefixes"],
          "shifts", counters["shifts"], "unresolved", counters["unresolved"])
    assert counters["unresolved"] == 0
    return counters["prefixes"], counters["shifts"]


expected = {4: [(35,27), (158,5200)], 12: [(35,27), (148,4730)],
            None: [(35,24), (109,2584)]}
for e, values in expected.items():
    assert [explore(t, e) for t in (41,53)] == values
