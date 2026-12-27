"""Independently reconstruct both reciprocal certificates using exact arithmetic."""
from ast import literal_eval
from fractions import Fraction as Q
from math import isqrt, lcm, prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

root = Path(__file__).resolve().parent
ledger = (root / "ElecampaneLedger.lean").read_text()
rows = (root / "ElecampaneRows.lean").read_text()
# First coefficient column of CotinusTable.ctiData on the union of the key sets.
coeff = {7: 570359, 37: 503956, 43: 10387, 67: 31998, 127: 4251, 151: 47233, 157: 571534, 163: 130009, 241: 39635, 271: 563934, 373: 30428, 577: 504112, 607: 514822, 631: 26663, 967: 516448, 1087: 4000, 1291: 26663, 2311: 882813, 2887: 32895, 3001: 126525, 3343: 32895, 3361: 27512, 3607: 522728, 4597: 9434, 5167: 502674, 5323: 34608, 8191: 526316, 10111: 28410, 11551: 52632, 12007: 12196, 13903: 52632, 14431: 12659, 17137: 526316, 19843: 45455, 21487: 11364, 22303: 12196, 24547: 62500}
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


def check(low):
    name = "Low" if low else "Middle"
    support = (17, 19, 41, 79) if low else (11, 17, 19, 41, 79)
    cutoff = 2**(22 if low else 19)
    ys = sorted(shifts(cutoff, (2, *support)))
    possible = {y for y in ys if y % 6 == 2 and prime(y - 1)}
    expected = {y - 1 for y in possible if y <= 32768 and y != 32}
    if low:
        expected.update((43, 373))
    lists = re.findall(r"\[([0-9, ]+)\]", ledger.split("def elcList")[1].split("def elcZ")[0])
    keys = literal_eval("[" + lists[0 if low else 1] + "]")
    assert keys == sorted(expected)
    assert all(prime(q) and 0 < coeff[q] <= scale for q in keys)
    pairs = literal_eval("[" + rows.split("def elcRows" + name)[1].split(":= [")[1].split("]")[0] + "]")
    excluded = [y for y, _ in pairs]
    assert excluded == [y for y in ys if y not in possible or y <= 32768]
    assert len(pairs) == len(set(excluded)) == (374 if low else 415)
    for y, d in pairs:
        if y % 6 == 2 and y > 2 and y != 32 and y - 1 not in keys:
            assert 1 < d < y - 1 and (y - 1) % d == 0

    B = lcm(*excluded)
    M = sum(B // y for y in excluded)
    assert f"fun y => {B}/y)).sum = {M}" in rows
    removed = sum(Q(1, y) for y in excluded)
    assert removed == Q(M, B)
    excess = prod(Q(s, s - 1) for s in support) - removed
    radius = Q(182 if low else 609, scale)
    assert 0 < excess <= radius
    weight = prod(Q(q * scale - coeff[q], (q + 1) * scale) for q in keys)
    lower = Q(31 * 61, 32 * 62) * weight * (1 - 2 * radius)
    upper = Q(2, 3) * (1 + Q(1, 2**17)) * (1 + Q(1, 11**(2 if low else 6))) * (1 + Q(1, 17**8))**4
    margin = (lower / upper - 1) * scale
    assert margin > (11 if low else 80)
    print(name, "keys", len(keys), "excluded shifts", len(pairs))
    print("Residual reciprocal sum at most", radius)
    print("Strict relative margin exceeds", int(margin), "parts per million")
    return set(keys)


if __name__ == "__main__":
    assert check(True) | check(False) == set(coeff)
