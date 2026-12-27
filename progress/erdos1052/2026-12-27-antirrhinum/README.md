# Zero relative density for prime quotient indices

Write ν₂(n) for the exponent of 2 in n. Let W(H) consist of the integers t ≤ H for which there exist n, a finite set S and a prime q satisfying

    FiveNoFive.Data n S,    t ∣ ν₂(n),    2^t + 1 = 3q.

The set counts **distinct indices**, taking the union over all witnesses with no upper bound on n. The Data hypotheses specify the two restricted repeated-prime supports in the no-five case. The proof uses no bound on the odd cost and no CamelliaFree assumption.

In [AntirrhinumComplete](AntirrhinumComplete.lean), the theorem `atr_count` gives one constant C > 0 such that whenever ℓ(H) = floor(log₂ H) ≥ 15872,

    |W(H)|² · ℓ(H)³ ≤ C · H².

The theorem `atr_sparse` gives a direct comparison with π(H), the number of primes through H. For each natural k, all sufficiently large H satisfy

    k · |W(H)| < π(H).

This also holds when t must equal ν₂(n), by `atr_exponents`. In particular these counts are negligible relative to π(H). The proof does not show that there are only finitely many such indices. It does not control all indices with composite (2^t+1)/3 or resolve Erdős 1052.

## Excluded residues

[Transfer](AntirrhinumTransfer.lean) extends the [Anthyllis](../2026-12-27-anthyllis/README.md) restriction to divisors t of the full exponent. Since the full exponent is odd, q divides 2^ν₂(n)+1. The argument using the prime divisors of q+1 therefore still applies. For t ≥ 17 and each prime 8192 ≤ p < t, t avoids 0 modulo p. When p ≡ 2 modulo 3 it also avoids 2.

## Sieve estimate

Write s = floor(ℓ(H)/15872), r = 31s, X = 2^(2r), D = 2^(128r) and N = H+1. Then D⁴ ≤ N. Consider the primes from 8192 through X. If a prime p excludes a residues as above, write λ(p) = a/(p−a). Give each excluded residue weight −1 and each allowed residue weight λ(p). [Weight](AntirrhinumWeight.lean) and [Product](AntirrhinumProduct.lean) verify that the mean is zero and the second moment is λ(p).

[Cost](AntirrhinumCost.lean), [Family](AntirrhinumFamily.lean) and [Mass](AntirrhinumMass.lean) truncate the subset expansion of ∏(1+λ(p)) at total cost 128r, using 1+ℓ(p) as the cost of p. The resulting family has at most D sets and each set has prime product at most D. Its total mass G retains at least half the product. Thus 4G² ≥ s³ δ⁴ by Anthyllis, where δ is the fixed positive Euler factor for a number divisible by all primes through 2^64.

For t > X in W(H), the sum of the products of the local weights over the retained family equals G. The [correlation bound](AntirrhinumCorrelation.lean) uses an auxiliary second coordinate to reuse the [Alnus](../2026-12-27-alnus/README.md) box estimates. The mixed terms vanish on complete periods. The total boundary error is at most 3ND⁴ ≤ 3N². After cancelling the extra coordinate, [Sieve](AntirrhinumSieve.lean) gives |{t ∈ W(H) with t > X}| · G ≤ 4N.

[Small](AntirrhinumSmall.lean) and [Bound](AntirrhinumBound.lean) incorporate the first X indices. [Scale](AntirrhinumScale.lean) converts the estimate to ℓ(H), and [Relative](AntirrhinumRelative.lean) uses the elementary lower bound on π(H) proved in [Ageratum](../2026-12-27-ageratum/README.md).

## Verification

[check.py](check.py) tests exact means and second moments at 31 primes above 8192. A reduced period of 5,005 lets it check all 256 pairwise sums for 16 subsets and three incomplete intervals by direct enumeration. The [independent run](independent.log) also checks 20,000 scale boundaries. These are arithmetic checks of the ingredients.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 13 modules and 38 matching named axiom reports. The [kernel replay](kernel.log) checked all 100 declarations, including 91 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md) and [Anthyllis](../2026-12-27-anthyllis/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AnthyllisComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
