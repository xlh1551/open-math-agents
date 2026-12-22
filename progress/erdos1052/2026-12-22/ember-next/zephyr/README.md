# Zephyr | A finite upper bound for two linear forms

[Yucca's density note](../yucca/DENSITY.md) studies how often an exponent e can have a witness of height h with a small gap g = e+4−4h. This stage formalizes the second moment and the finite sieve bound (4) from that note.

## Sieve theorem

Fix integers g ≥ 0, D ≥ 1 and N ≥ D⁴. Let S consist of heights 1 ≤ h ≤ N such that for every prime 4 < p ≤ D with g ≢ 4 modulo p,

    h ≢ 0  and  4h+g ≢ 4   (mod p).

Put R = 6|g−4|. Let B consist of squarefree b from 1 through D coprime to R. Write ω(b) for the number of distinct prime factors and put

    H(D,g) = ∑_{b∈B} 2^ω(b)/b.

[zephyr_sieve](ZephyrSieve.lean) proves **|S| H(D,g) ≤ 2N**. In Lean the variable x runs from 0 through N−1 and h = x+1. The [divisor set](ZephyrDivisors.lean) uses truncated natural subtraction in both directions to calculate |g−4|. At g = 4 the set B consists of 1 alone. The density application uses odd g ≥ 3.

## Proof

* Each prime contributes a function f_p equal to 2/p minus the number of marked residues hit by h. Exactly two residues are marked. [ZephyrMark](ZephyrMark.lean), [ZephyrLocal](ZephyrLocal.lean) and [ZephyrMoment](ZephyrMoment.lean) prove |f_p| ≤ 1, complete sum zero and complete square sum 2−4/p.
* Let F_b be the product of f_p over the primes dividing b. To evaluate a complete period, write each input as jM+i, where M is the product of all but one prime p. As j ranges from 0 to p−1, the new factor samples every residue modulo p exactly once and the old factors depend only on i. [ZephyrAffine](ZephyrAffine.lean) and [ZephyrProduct](ZephyrProduct.lean) prove the product identity over rational numbers.
* For two distinct squarefree indices b,c some prime occurs in just one. That factor has sum zero, so [the complete sum of F_b F_c vanishes](ZephyrOrthogonal.lean). For b = c the [diagonal sum](ZephyrDiagonal.lean) is at most 2^ω(b). A period has length at most bc. [ZephyrTail](ZephyrTail.lean) and [ZephyrPair](ZephyrPair.lean) handle the remaining incomplete period with error at most D² per pair.
* On S the sum T = ∑ F_b equals H. Summing over the at most D² pairs gives [the second moment inequality](ZephyrCount.lean), valid even without D⁴ ≤ N.

      |S| H² ≤ ∑_{h=1}^N T(h)² ≤ NH+D⁴.

  Since H ≥ 1, D⁴ ≤ N implies |S| H ≤ 2N. The algebraic statements [zephyr_mean_square](ZephyrSum.lean) and [zephyr_sift](ZephyrSift.lean) apply to arbitrary finite systems satisfying their correlation bounds.

## Application to the height gap

[ZephyrWitness](ZephyrWitness.lean) allows an odd e and a nonempty NettleForest whose root product divides 2^e+1. The cost h of its least label must be prime. For composite e the forest must satisfy [WoodruffAdmissible](../woodruff/WoodruffFactor.lean) at the least prime factor of e. All Data and CamelliaFree witnesses belong to this class.

For a fixed gap g take D ≥ 256, D⁴ ≤ N and M ≥ max(4D+g,256D⁴g). Then [zephyr_per_gap](ZephyrGap.lean) proves

    H(D,g) · #{M < e ≤ N admitting a witness with gap g} ≤ 2N.

Indeed h > D. If e is composite and has a prime factor at most D, Woodruff gives e < 256D⁴g ≤ M. Thus every such e and h avoid divisibility by primes through D, so x = h−1 survives the sieve. The [transfer](ZephyrTransfer.lean) sends x to 4(x+1)+g−4. Bounding the cardinality of the image counts distinct exponents without having to select witnesses.

[ZephyrCover](ZephyrCover.lean) gives the covering bound for the number of exponents with g ≤ Z. Charge M for the initial interval, then sum the remaining counts over odd gaps from 3 through Z. It also proves inclusion of the original five-prime witnesses. [zephyr_weighted](ZephyrGap.lean) accepts a lower bound r ≤ aH for nonnegative a to give r times the fixed-gap count at most 2Na. This is the input needed to obtain a bound of order NZ/log² N.

**Open work.** The harmonic lower bound on H, the averaged divisor sum and the final relative-density claim still need formalization. The [density argument](../yucca/DENSITY.md) is a paper proof written before Zephyr. See [NEXT.md](NEXT.md) for the proposed improvement. Neither the unrestricted logarithmic estimate nor Erdős 1052 follows from these results.

## Verification

Twenty new Lean modules contain 45 theorem reports. Separate portable and original replay directories used prebuilt dependencies. [audit.py](audit.py) checks every report and permits only propext, Classical.choice and Quot.sound. [check.py](check.py) performs exact arithmetic tests on 5689 complete periods, 600 small intervals and 240 sizes at or just above D⁴. It also checks the two linear forms on 6064 small arithmetic pairs. These pairs need not arise from forests. The 98 exact comparisons in [harmonic_check.py](harmonic_check.py) explore the proposed harmonic estimate in NEXT.md. They provide numerical evidence only.

For a full replay use Lean 4.33.1 with built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch and run `bash ember-next/zephyr/verify-all.sh` from the complete archive root. The optional original route additionally needs `CAMELLIA_FULL_UPSTREAM=1` and project dependencies including FiveNoFiveIndexShapes and FiveNoFiveSmallIndexSupport.
