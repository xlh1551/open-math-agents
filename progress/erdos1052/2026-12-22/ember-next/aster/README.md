# Aster | Counting prescribed height gaps in any interval

Use the restricted [Camellia](../camellia/README.md) hypotheses. Let e = v₂(n), h = bayHeight d and g = e+4−4h. A failure means 4h+⌊log₂ e⌋ > e+15. Set t = ⌊log₂ N⌋ for N ≥ 1 and write σ(m) = ∑_{a∣m} 1/a.

## Any finite set of gaps

Choose any finite set G of nonnegative integers. Count each exponent e in [E,E+N) once if some failure at e has g in G. For this count P, [aster_arbitrary](AsterSet.lean) proves, for t ≥ 252,

    t²P ≤ N (1 + 64 ∑ σ(6|g−4|)²),

where the sum is over odd g ≥ 3 in G. No upper bound on g in terms of the interval length is assumed. There is no width or primality restriction.

For G contained in [0,Z], Z ≥ 1, [aster_initial](AsterInitial.lean) gives

    t²P ≤ 6145 N Z

for **all lengths**. The coefficient is one hundredth of the one in [Anise](../anise/AniseCount.lean), with the interval free to start anywhere. The objects counted are the exceptional exponents in the restricted problem. Anise also counted an abstract forest witness class.

## Direct witness form

When 2Z ≤ t the last bound applies even if the failure assumption is dropped. [aster_all](AsterAll.lean) counts every e in the interval admitting any n, S, d with `FiveNoFive.Data n S`, `CamelliaFree n S d`, and e+4−4h ≤ Z. The proof includes the initial range of small exponents. In particular outside a set of at most 6145NZ/t² positions, 4h+Z < e+4 for every such witness when t is positive.

The constants can leave these estimates larger than N. Even when useful, the estimates permit individual failures. They leave the general height and cost bounds and Erdős 1052 open.

## Proof

Take t ≥ 252, r = ⌊t/9⌋, X = 2^(2r), M = 9X⁴t and L = ⌊N/48⌋+1. The [cutoff](AsterScale.lean) gives t²M ≤ N, 45(L+X⁴) ≤ N and t² ≤ 90r². Charge all exponents below M once. For e ≥ M, [Parsley](../parsley/ParsleyData.lean) forces every prime factor of an exceptional e above X, even for e arbitrarily far from zero. Its corresponding prime height h exceeds X too. A witness with 2g ≤ t in this range automatically fails since ⌊log₂ e⌋ ≥ 8r ≥ g+12.

Fix g. On failure [Jasmine](../jasmine/JasminePhase.lean) gives h ≡ 1 modulo 4, so e ≡ g modulo 16, and Data gives e ≡ 1 modulo 6. Start with the least exceptional e₀ ≥ M in the interval with this gap. Then e = e₀+48i and h = h₀+12i with 0 ≤ i < L. [AsterTransfer](AsterTransfer.lean) embeds these exponents in a sifted set of indices excluding divisibility of both h and 4h+g−4 by the relevant primes through X.

[Zephyr's weights](../zephyr/README.md) have periods coprime to 12. [AsterAffine](AsterAffine.lean) preserves full-period sums along this progression. With P₍g₎ the remaining count at this gap, the [mean square estimate](AsterSieve.lean) gives P₍g₎ H ≤ L+X⁴ for the Zephyr mass H. [Anise](../anise/AniseBound.lean) gives r² ≤ 32σ(6|g−4|)²H. Combining proves the [per-gap bound](AsterBound.lean) with coefficient 90·32/45 = 64. Summation gives the arbitrary-set inequality. For initial gaps use ∑ σ(6|g−4|)² ≤ 96Z. For t < 252 use [Zamia](../zamia/README.md) for failures and the residue class modulo 6 with g ≥ 3 for the direct witness form.

## Verification

Lean 4.33.1, 11 modules and 29 axiom reports. The two stage replays use empty output directories with prebuilt portable and original dependencies. For a cumulative replay see [Camellia](../camellia/README.md) and run `bash ember-next/aster/verify-all.sh` from the archive root. Independent exact checks in `python3 -B check.py` cover 6,836 periods, 3,845 logarithm scales and 26,616 positions at fixed gaps.
