"""Check the fixed Veronica53 arithmetic and its connection to the Lean sources."""

from ast import literal_eval
from math import isqrt, prod
from pathlib import Path
import re


# Each start divides 2^index + 1. Complement rows use an odd divisor
# of the last ordinary prime plus one. Direct rows use the start itself.
BRANCH = (31, 715827883)
COMPLEMENTS = {
    37: ((25781083,), 6445271),
    43: ((2932031007403,), 733007751851),
    61: ((768614336404564651,), 192153584101141163),
    67: ((7327657, 281833), 3437),
    79: ((201487636602438195784363,), 50371909150609548946091),
    109: ((104124649,), 5),
    127: ((56713727820156410577229101238628035243,), 251),
    139: ((4506937,), 132557),
    151: ((18717738334417,), 2351),
}
STOP_INDEX = 73
STOP_CHAIN = (1753, 877, 439, 5)
DIRECT = {97: 971, 103: 415141630193, 157: 17751783757817897}
REPEATED = {11, 17, 19, 41, 53, 79}


def trial_prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, isqrt(n) + 1))


def certificate_name(p):
    # Keep the longest witness name short enough for a one-line Lean report.
    return "vrc_lucas127" if p == COMPLEMENTS[127][0][0] else f"vrc_prime{p}"


def check_lucas(bases):
    certificates = re.findall(
        r"^theorem (vrc_prime\d+|vrc_lucas127) : Nat\.Prime (\d+) := by\n"
        r"  apply FermatIndexClosure\.prime_certificate \(a:=(\d+)\) "
        r"\(fuel:=(\d+)\) \(fs:=(\[[^\n]*?\])\)",
        bases,
        re.MULTILINE,
    )
    assert len(certificates) == 22
    primes = set()
    for label, value, witness, fuel, factor_text in certificates:
        p, a, fuel = int(value), int(witness), int(fuel)
        assert label == certificate_name(p) and p not in primes
        factors = literal_eval(factor_text)
        assert all(q in primes or (q <= 2731 and trial_prime(q)) for q, _ in factors)
        assert p - 1 < 2**fuel and prod(q**power for q, power in factors) == p - 1
        assert pow(a, p - 1, p) == 1
        assert all(pow(a, (p - 1) // q, p) != 1 for q, _ in factors)
        primes.add(p)
    return primes


def check_exclusions(bases, primes):
    theorem_bodies = dict(
        re.findall(r"^theorem (\w+)(.*?)(?=^theorem |^#print axioms )",
            bases,
            re.MULTILINE | re.DOTALL,)
    )
    index, start = BRANCH
    assert 2**index + 1 == 3 * start
    assert start in primes
    assert f"show (arnU {index}).Prime from vrc_prime{start}" in theorem_bodies[f"vrc_index{index}"]

    for index, (path, witness) in COMPLEMENTS.items():
        body = theorem_bodies[f"vrc_index{index}"]
        assert (2**index + 1) % path[0] == 0
        assert f"vrc_badIndex (q := {path[0]}) {certificate_name(path[0])}" in body
        assert all(q in primes and q != 2 and q not in REPEATED for q in path)
        for parent, child in zip(path, path[1:]):
            assert (parent + 1) % child == 0
            assert f"vrc_block_step vrc_prime{parent}" in body
            assert f"vrc_prime{child}" in body
        assert (path[-1] + 1) % witness == 0
        assert witness % 2 == 1 and witness % 3 == 2
        assert all(witness % q != 0 for q in (11, 17, 41, 53))
        assert f"vrc_block_complement (u := {witness}) {certificate_name(path[-1])}" in body

    assert (2**STOP_INDEX + 1) % STOP_CHAIN[0] == 0
    assert all(trial_prime(q) and q != 2 and q not in REPEATED for q in STOP_CHAIN)
    assert STOP_CHAIN[-1] % 3 == 2
    for parent, child in zip(STOP_CHAIN, STOP_CHAIN[1:]):
        assert (parent + 1) % child == 0
        body = theorem_bodies[f"vrc_stop{parent}"]
        assert "vrc_block_step" in body and f"vrc_stop{child}" in body
    assert "vrc_block_residue" in theorem_bodies[f"vrc_stop{STOP_CHAIN[-1]}"]
    assert f"vrc_badIndex (q := {STOP_CHAIN[0]})" in theorem_bodies[f"vrc_index{STOP_INDEX}"]
    assert f"vrc_stop{STOP_CHAIN[0]}" in theorem_bodies[f"vrc_index{STOP_INDEX}"]

    for index, witness in DIRECT.items():
        assert witness % 3 == 2 and (2**index + 1) % witness == 0
        assert f"vrc_badIndex_divisor (v:={witness})" in theorem_bodies[f"vrc_index{index}"]

    candidates = tuple(range(31, 163, 6))
    excluded = sorted({BRANCH[0], STOP_INDEX, *COMPLEMENTS, *DIRECT})
    composites = [value for value in candidates if not trial_prime(value)]
    assert excluded == [value for value in candidates if trial_prime(value)]
    assert trial_prime(163) and 163 % 6 == 1
    lower = theorem_bodies["vrc_base_lower"]
    assert tuple(map(int, re.findall(r"p = (\d+)", lower))) == candidates
    assert list(map(int, re.findall(r"exact vrc_index(\d+) D div", lower))) == excluded
    assert list(map(int, re.findall(r"show ¬Nat\.Prime (\d+)", lower))) == composites
    return len(excluded), len(composites)


def main():
    folder = Path(__file__).resolve().parent
    bases = (folder / "Veronica53Bases.lean").read_text(encoding="utf-8")
    complete = (folder / "Veronica53Complete.lean").read_text(encoding="utf-8")
    assert bases.startswith("import Verbena53Complete\n")
    assert complete.startswith("import Veronica53Bases\n")
    assert "vrb_complete D large cost at60" in complete
    assert "vrc_base_lower D pr div low res" in complete
    assert "p.Prime ∧ 163 ≤ p ∧ p % 6 = 1 ∧ 0 < k ∧ k ≤ 3" in complete
    assert "(k = 3 → 13567 ∈ lotChosen n S) ∧ p^k = padicValNat 2 n" in complete
    count = 0
    for source in (bases, complete):
        assert "\nnamespace FiveSeedForest\n" in source
        assert source.endswith("\nend FiveSeedForest\n")
        theorems = re.findall(r"^theorem (\w+)", source, re.MULTILINE)
        reports = re.findall(r"^#print axioms (\w+)", source, re.MULTILINE)
        assert theorems == reports
        count += len(reports)
    primes = check_lucas(bases)
    excluded, composites = check_exclusions(bases, primes)
    print(f"Veronica53: 2 modules, {count} theorem reports")
    print(f"Lucas primality checked for {len(primes)} certificates")
    print(f"Exact exclusion witnesses checked for {excluded} prime indices")
    print(f"Trial division covers {composites} composite candidates below 163")
    print("Source checks passed for the lower bound and Verbena conclusion")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization to enable assertions.")
    main()
