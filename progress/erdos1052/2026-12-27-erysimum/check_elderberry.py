"""Recompute the three shift tables and all four sets of forced primes exactly."""
from ast import literal_eval
from fractions import Fraction as Q
from math import isqrt, lcm, prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

root = Path(__file__).resolve().parent
ledger = (root / "ElderberryLedger.lean").read_text()
# First column of CotinusTable.ctiData restricted to the listed keys.
coeff = {7: 570359, 31: 564484, 37: 503956, 43: 10387, 67: 31998, 127: 4251, 151: 47233, 157: 571534, 163: 130009, 211: 511962, 241: 39635, 271: 563934, 373: 30428, 577: 504112, 607: 514822, 631: 26663, 967: 516448, 1087: 4000, 1291: 26663, 1801: 190341, 2311: 882813, 2887: 32895, 3001: 126525, 3343: 32895, 3361: 27512, 3391: 525391, 3607: 522728, 4027: 502000, 4597: 9434, 4663: 45455, 5167: 502674, 5323: 34608, 7207: 7353, 8191: 526316, 10111: 28410, 11551: 52632, 12007: 12196, 13567: 12196, 13903: 52632, 14431: 12659, 16111: 52632, 16747: 506330, 17137: 526316, 19843: 45455, 21487: 11364, 22153: 125500, 22303: 12196, 24547: 62500}
scale = 10**6

def shifts(cut, primes, value=2):
    """Enumerate products recursively with one factor of 2 already present."""
    if not primes:
        yield value
    else:
        p, *others = primes
        while value <= cut:
            yield from shifts(cut, others, value)
            value *= p


def prime(x):
    return x >= 2 and all(x % d != 0 for d in range(2, isqrt(x) + 1))


def weight(q):
    return Q(q * scale - coeff[q], (q + 1) * scale)


def catalogue(name, support, exponent, count, ppm, idx):
    rows = (root / ("Elderberry" + name + ".lean")).read_text()
    candidates = sorted(shifts(2**exponent, (2, *support)))
    possible = {y for y in candidates if y % 6 == 2 and prime(y - 1)}
    expected = {y - 1 for y in possible if y <= 32768}
    if 11 not in support:
        expected.update((43, 373))
    lists = re.findall(r"\[([0-9, ]+)\]", ledger.split("def eldList")[1].split("def eldZ")[0])
    keys = literal_eval("[" + lists[idx] + "]")
    assert keys == sorted(expected)
    assert all(prime(q) and 0 < coeff[q] <= scale for q in keys)
    pairs = literal_eval("[" + rows.split("def eldRows" + name)[1].split(":= [")[1].split("]")[0] + "]")
    excluded = [y for y, _ in pairs]
    assert excluded == [y for y in candidates if y not in possible or y <= 32768]
    assert len(pairs) == len(set(excluded)) == count
    for y, d in pairs:
        if y % 6 == 2 and y > 2 and y - 1 not in keys:
            assert 1 < d < y - 1 and (y - 1) % d == 0

    B = lcm(*excluded)
    M = sum(B // y for y in excluded)
    assert f"fun y => {B}/y)).sum = {M}" in rows
    removed = sum(Q(1, y) for y in excluded)
    assert removed == Q(M, B)
    excess = prod(Q(s, s - 1) for s in support) - removed
    radius = ppm / Q(scale)
    assert 0 < excess <= radius
    print(name, "keys", len(keys), "exclusions", len(pairs), "reciprocal sum remaining at most", radius)
    return set(keys), radius


def mode(t, status, data, floor, expected_count):
    keys, radius = data
    low = status == "low"
    pair = status != "high"
    use = sorted(keys - ({31} if pair else set()))
    upper = Q(2, 3) * (1 + Q(1, 2**17)) * (1 + Q(1, 11**(2 if low else 6))) * (1 + Q(1, 17**8))**4
    base = (Q(31 * 61, 32 * 62) if pair else 1) * (1 - 2 * radius)
    lower = base * prod(weight(q) for q in use)
    assert int(lower * scale / upper) == floor
    forced = []
    for q in use:
        credit = Q(1999, 2000) if low and q == 373 else 1
        missing = base * credit * prod(weight(p) for p in use if p != q)
        assert (missing > upper) == (weight(q) < Q(floor, scale) * credit)
        if missing > upper:
            forced.append(q)
    assert len(forced) == expected_count
    print(t, status, "floor in millionths", floor, "forced terminals", len(forced), forced)
    return set(forced)


if __name__ == "__main__":
    first = catalogue("FortyOne", (11, 17, 19, 41, 79), 22, 744, 373, 1)
    small = catalogue("Low", (17, 19, 53, 79), 19, 215, 257, 0)
    second = catalogue("FiftyThree", (11, 17, 19, 53, 79), 21, 593, Q(3534, 10), 2)
    assert first[0] | second[0] == set(coeff)
    # Bound the cost of any different terminal assigned to the key 373.
    for q in first[0] | second[0]:
        if q not in {43, 373} and (q + 1) % 11 == 0 and (q + 1) % 121:
            assert weight(q) >= Q(1999, 2000)
    assert 1 - Q(2, 32768) >= Q(1999, 2000)
    sets = [mode(41, "high", first, 998438, 16), mode(53, "low", small, 998117, 12),
            mode(53, "middle", second, 999206, 18), mode(53, "high", second, 997093, 11)]
    assert {43, 373} <= sets[1] and (43 + 1) * (373 + 1) % 121 == 0
    print("Common to all four lists", sorted(set.intersection(*sets)))
