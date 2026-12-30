"""Independently check the Amaryllis53 chain scan and modular witness.

Run with python3 -B check.py /path/to/ember-next or with no argument
from the Amaryllis53 package among its pinned dated siblings.
"""
from ast import literal_eval
from collections import Counter
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

CAP = 2**27
LOW = 58000
FUEL = 12
REPEAT = {11, 17, 19, 53, 79}
EXPECTED = {623617, 10383361, 68662273}
ROOT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent


def pinned(package, name, digest):
    for directory in (package, f"2026-12-28-{package}"):
        file = ROOT / directory / (name + ".lean")
        if file.is_file():
            data = file.read_bytes()
            assert sha256(data).hexdigest() == digest, file
            return data.decode()
    raise FileNotFoundError(name)


def catalogue():
    adonis = pinned("adonis53", "Adonis53Smooth",
                    "e98331a3ea3859a29aec31bb95963d0995c2e915696d5b8850543c07c5723193")
    ajuga = pinned("ajuga53", "Ajuga53Search",
                   "cd5afc8cd6d4c1119c72528881c3c385869b3c4cf37adfe2ca9228db19c05983")
    pinned("oxalis53", "Oxalis53Scan",
           "fbc5823e6f2da534ece4a6b006bada3ea9418cd258a1756bc7b0ec27d60e8428")
    pinned("oxalis53", "Oxalis53Generate",
           "20cee7f6adee91fc5898105424a616b7c6c7f4c6a8fdd6a8824c7b4ac0c02d00")
    pinned("phlox53", "Phlox53Power",
           "f0f625290684e62f005eeac0cd4853ec4836da7456ebd9d2dd22d3063188acd0")
    factors = literal_eval(adonis.split("def adoSupport : List ℕ := ")[1].split("]")[0] + "]")
    sieve = literal_eval(ajuga.split("def ajuDivisors : List ℕ :=")[1].split("def ajuSieve")[0].strip())
    assert len(factors) == 61 and factors == sorted(set(factors))
    assert set(factors[:5]) == REPEAT and max(factors) < LOW
    assert len(sieve) == 100 and all(1 < q < LOW for q in sieve)
    return factors, prod(sieve)


def fermat64(p):
    # Mirror the six-digit modular filter and verify it against Python pow.
    exponent = p - 1
    residue = 1
    for shift in reversed(range(0, p.bit_length(), 6)):
        residue = pow(residue, 64, p) * 2**((exponent >> shift) % 64) % p
    assert residue == pow(2, exponent, p)
    return residue == 1


def scan(factors, sieve):
    assert CAP < LOW**2 and CAP <= (LOW - 1) * 2**FUEL
    stats, paths = Counter(), {}

    def visit_child(r, fuel, path):
        assert fuel >= 0
        stats["scans"] += 1
        lo, top = LOW // r, CAP // r
        log_top = top.bit_length() - 1

        def products(u, start, steps):
            assert steps > 0
            stats["products"] += 1
            if lo < u:
                p = u * r - 1
                assert LOW <= p and p + 1 <= CAP and CAP <= (p - 1) * 2**fuel
                stats["callbacks"] += 1
                if p % 6 == 1 and gcd(p, sieve) == 1:
                    stats["Fermat powers"] += 1
                    if fermat64(p):
                        assert p % 3072 != 1 or p in EXPECTED
                        assert p not in paths
                        paths[p] = path + (p,)
                        if 2 * p <= CAP:
                            assert fuel > 0, paths[p]
                            visit_child(p, fuel - 1, paths[p])
            for index in range(start, len(factors)):
                q = factors[index]
                if u * q > top:
                    break
                products(u * q, index + (q not in REPEAT), steps - 1)

        for i in range(1, log_top + 1):
            products(2**i, 0, log_top + 1)

    visit_child(1, FUEL, ())
    assert stats == dict(scans=1352, products=22628, callbacks=22215, **{"Fermat powers": 3001})
    assert len(paths) == 1887
    print(f"Cap 2^27, fuel {FUEL}: {dict(stats)}")
    return paths


def closure(factors, sieve):
    # Build bounded odd products by adjoining a complete exponent for each
    # factor. No recursive child scans or child paths enter this calculation.
    previous = set()
    for round_index in range(1, FUEL + 3):
        odds = {1}
        for q in factors + sorted(previous):
            layer = {w * q for w in odds if w * q <= CAP // 2}
            odds.update(layer)
            if q in REPEAT:
                while layer:
                    layer = {w * q for w in layer if w * q <= CAP // 2}
                    odds.update(layer)
        hits = set()
        for odd in odds:
            shift = 2 * odd
            while shift <= CAP:
                p = shift - 1
                if p >= LOW and p % 6 == 1 and gcd(p, sieve) == 1 and pow(2, p - 1, p) == 1:
                    hits.add(p)
                shift *= 2
        assert previous <= hits
        if previous == hits:
            return hits, round_index
        previous = hits
    raise AssertionError("Closure failed to stabilize")


def check_witness(factors, paths):
    p = 68662273
    chain = (903451, 34331137, p)
    odd_factors = (20533, 19)
    assert paths[p] == chain and set(odd_factors) <= set(factors)
    assert tuple(q + 1 for q in chain) == (4 * 11 * 20533, 2 * 19 * chain[0], 2 * chain[1])
    assert all(all(q % d for d in range(2, isqrt(q) + 1)) for q in chain)
    assert 2**24 < p < CAP and p % 3072 == 1 and (p - 1) % 24576 == 21504
    odd = 67053
    power = 17**512 % p
    assert odd % 2 == 1 and pow(power, odd, p) == pow(17, 512 * odd, p) == 1
    assert pow(p - 1, odd, p) == p - 1
    print(f"Witness chain: {chain}; each prime and shift verified.")
    print(f"17^512 mod {p} = {power}; 17^(512*{odd}) mod {p} = 1.")


def main():
    factors, sieve = catalogue()
    paths = scan(factors, sieve)
    hits, rounds = closure(factors, sieve)
    assert hits == paths.keys() and rounds == 6
    print(f"Full fixed-point closure matches all {len(hits)} survivors after {rounds} passes.")
    eligible = {p for p in hits if p % 3072 == 1}
    assert eligible == EXPECTED
    print("Residue 1 mod 3072:", sorted(eligible))
    check_witness(factors, paths)


if __name__ == "__main__":
    main()
