# Zamia | Zero upper Banach density for the full exceptional set

Let P count the distinct exponents e in [E,E+N) for which there exists a divisor d with [PoppyBad e d](../poppy/PoppyData.lean). This means that some n, S and d satisfy the restricted [Camellia hypotheses](../camellia/README.md) and violate 4h+⌊log₂ e⌋ ≤ e+15, with e = v₂(n) and h = bayHeight d.

Put t = ⌊log₂ N⌋. [ZamiaUniform](ZamiaUniform.lean) proves

    t P ≤ 14 N,     and     t P ≤ 10 N when t ≥ 83.

This is uniform in E and includes **every width and composite as well as prime e**. For every k ≥ 1 and N ≥ 2^(14k), at most N/k positions in any interval can be exceptional. In particular the exceptional set has zero upper Banach density, even if intervals are translated arbitrarily far from zero. [Ylang](../ylang/README.md) gives stronger powers for prime e in a width band.

The denominator is the length of the interval. This result allows individual failures and gives no relative density among prime exponents or represented witnesses. The general height estimate, the cost bound and Erdős 1052 remain open.

## Progressions

For D ≥ 1, count i < N such that E+Di is exceptional. The count P′ satisfies [t P′ ≤ 43 σ(6D) N](ZamiaInterval.lean), improving to 22 σ(6D) N for t ≥ 80. Here σ(m) = ∑_{a∣m} 1/a. The dependence on D matters. This bound gives uniform sparsity under translation for fixed D.

## Proof

1. Suppose t ≥ 80. Set r = ⌊t/5⌋, X = 2ʳ and M = 9X⁴t. [ZamiaScale](ZamiaScale.lean) uses 225(r+1)² ≤ 2ʳ to prove tM ≤ 2ᵗ. If a prime p ≤ X divides an exceptional e, [Parsley](../parsley/ParsleyData.lean) gives e < 9X⁴⌊log₂ e⌋. But 9X⁴s ≤ 2ˢ for every s ≥ t by induction, so e < M. At most M positions of the progression lie below M.
2. For other positions write i = x+1. Sieve the values E+D(x+1) against primes at most X. For squarefree b ≤ X coprime to 6D take the product over p dividing b of the [weights](ZamiaLocal.lean) 1/p − 𝟙[p divides E+D(x+1)]. Each weight has zero sum and squared sum 1−1/p on a full period. [Different products](ZamiaPeriods.lean) have zero cross sum. The absolute value is at most one, so a partial period costs at most X² for each pair. This reuses [Zephyr's mean square inequality](../zephyr/ZephyrSift.lean).
3. Let H = ∑ 1/b over these squarefree b and S the number of surviving x in [0,N). [ZamiaCount](ZamiaCount.lean) gives SH² ≤ NH + X⁴. Since H ≥ 1 and 64X⁴ ≤ N, SH ≤ 65N/64. [Anise's harmonic decomposition](../anise/AniseFirst.lean) gives r ≤ 4σ(6D)H. Finally 4t ≤ 21r, so [ZamiaCover](ZamiaCover.lean) gives tP′ ≤ (1 + (1365/64)σ(6D)) N. Use σ(6D) ≥ σ(6) = 2. For t < 80 use P′ ≤ N.
4. In an interval, every exceptional exponent is 1 modulo 6. [ZamiaResidue](ZamiaResidue.lean) injects these exponents into a single progression of step 6 and length L = ⌈N/6⌉. For t ≥ 83, ⌊log₂ L⌋ ≥ t−3 and σ(36) = 91/36. Thus tP ≤ 59L ≤ 10N. For smaller t use P ≤ L and, when N < 512, P ≤ N.

## Verification

Lean 4.33.1, 11 modules and 41 axiom reports. Each stage replay uses an empty output directory with prebuilt dependencies, once on the portable path and once on the original path. For a full portable replay follow [Camellia](../camellia/README.md) and run `bash ember-next/zamia/verify-all.sh` in the cumulative archive. The exact independent checks in `python3 -B check.py` cover 2,516 pair correlations, 96 small sieves, 4,921 logarithm scales and 6,168 translated intervals.
