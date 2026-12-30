"""Check Ambrosia53's finite arithmetic with Python integers.

Run python3 -B check.py [ROOT]. ROOT defaults to the package's parent,
where the dated predecessor packages are siblings.
"""
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent
BOUND = 2048
THRESHOLD = 107
COUNT = 19


def pinned(package, module, digest):
    directories = [ROOT / package, *sorted(ROOT.glob(f"20??-??-??-{package}"), reverse=True)]
    for directory in directories:
        path = directory / (module + ".lean")
        if path.is_file():
            data = path.read_bytes()
            assert sha256(data).hexdigest() == digest, path
            return data.decode()
    raise FileNotFoundError(module)


def base_levels():
    carlina = pinned("carlina", "CarlinaTable",
                     "5374cb61639eed7a139700fafbe503da13f70dedeb40e555f31eb7e335533129")
    yarrow = pinned("yarrow53", "Yarrow53Level",
                    "a66d3e7578b86a3c3f9292668d3bb16673a236999e88f88932e564aa46168a54")
    definition = re.search(r"^def crlLabels \(t : ℕ\) : Finset ℕ := \{([0-9,t ]+)\}$", carlina, re.M)
    assert definition
    bases = [int(token) for token in definition[1].replace("t", "53").split(",")]
    assert bases == [11, 17, 19, 53, 79]
    definition = re.search(r"^def yrrLevel \(s : ℕ\) : ℕ :=\n  ([^\n]+)$", yarrow, re.M)
    assert definition
    branches = dict((int(s), int(k)) for s, k in re.findall(r"if s = (\d+) then (\d+) else ", definition[1]))
    default = int(definition[1].rsplit(" else ", 1)[1])
    assert definition[1] == "".join(f"if s = {s} then {k} else " for s, k in branches.items()) + str(default)
    return {s: branches.get(s, default) for s in bases}


def divisors(n):
    result = set()
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            result.update((d, n // d))
    return result


def totient(n):
    value, remaining = n, n
    for p in range(2, isqrt(n) + 1):
        if remaining % p == 0:
            value -= value // p
            while remaining % p == 0:
                remaining //= p
        if remaining == 1:
            break
    if remaining > 1:
        value -= value // remaining
    return value


def audit_indices(levels):
    acanthus = pinned("acanthus53", "Acanthus53Factor",
                      "be249b17a51232dfed3b9c4b8d716467c277269a6a612fbabab41bbbab9c1aef")
    assert r"def acnIndices (a : ℕ) := (2*a).divisors \ a.divisors" in acanthus
    exponents = set(range(5)) | set(levels.values()) | {11}
    indices_checked = 0
    for k in sorted(exponents):
        for odd in (1, 3, 5, 9, 15):
            a = (2**k) * odd
            indices = divisors(2 * a) - divisors(a)
            assert indices == {(2**(k + 1)) * d for d in divisors(odd)}
            for d in indices:
                u = 2 * a // d
                assert d * u == 2 * a and u % 2 == 1
                assert d % 2**(k + 1) == 0
                phi = totient(d)
                assert phi >= 2**k and phi % 2**k == 0
                if d <= 256:
                    assert phi == sum(gcd(i, d) == 1 for i in range(1, d + 1))
                indices_checked += 1
    print(f"Totient audit: {indices_checked} finite index cases, not a proof of the general implication.")


def main():
    levels = base_levels()
    print("Base, yrrLevel, exponent, floor(log2 of exact power)")
    equal = []
    for s, k in levels.items():
        exponent = 2**min(11, k)
        value = (s - 1)**exponent
        assert value >= 2**BOUND
        if value == 2**BOUND:
            equal.append(s)
        print(s, k, exponent, value.bit_length() - 1)
    assert equal == [17]
    print("All five exact inequalities hold. Base 17 attains equality.")
    combined = COUNT * THRESHOLD
    assert combined == 2033 < BOUND
    assert (2**THRESHOLD)**COUNT == 2**combined < 2**BOUND
    print(f"{COUNT} * {THRESHOLD} = {combined} < {BOUND}, with {BOUND - combined} bits of slack.")
    audit_indices(levels)


if __name__ == "__main__":
    main()
