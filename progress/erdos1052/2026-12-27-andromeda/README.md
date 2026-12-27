# A bound on the sum of root frequencies

For a prime p let λ(p) be the number of roots of t²+t+1 modulo p, divided by p. Write T = floor(log₂ r). [AndromedaMean](AndromedaMean.lean) proves that if T ≥ 1024 and S is any set of primes in [8192, 2^(2r)], then

    ∑_{p ∈ S} λ(p) ≤ 47T/64.

[AndromedaComplete](AndromedaComplete.lean) specializes this bound to primes in the interval that do not divide a given M. These are the primes for which the congruence Mi ≡ t(Mj+1) can be solved for a unique residue i. The result helps estimate the number of prime factors of values of the quadratic form x²+xy+y². A bound on the exceptional pairs is still needed for the endpoint count in [Ambrosia](../2026-12-27-ambrosia/README.md). Erdős 1052 remains open.

## How the weighted estimate enters

Assign each p the cost c(p) = floor(log₂ p)+1. In each interval (4^t, 4^(t+1)] above the lower cutoff, [Cost](AndromedaCost.lean) uses the [Ageratum prime bound](../2026-12-27-ageratum/AgeratumPrimes.lean) and the two-root bound to show that ∑ λ(p)c(p) ≤ 32. Across all intervals the cost sum is at most 32r.

Expand ∏(1+λ(p)) over subsets A with weights ∏_{p ∈ A} λ(p). [Moment](AndromedaMoment.lean) shows that at least half of this weight lies on subsets of total cost at most 64r. Those subsets have product of primes at most 2^(64r). [Product](AndromedaProduct.lean) now applies [Anagallis](../2026-12-27-anagallis/README.md) and obtains

    ∏_{p ∈ S} (1+λ(p)) ≤ 4096r.

Finally each λ(p) is at most 1/4096. [Groups](AndromedaGroups.lean) extracts disjoint groups of mass between 1/32 and 129/4096 while enough mass remains. Each group raises the product by a factor of at least 33/32. Since (33/32)^23 ≥ 2, having 23(T+13) such groups would contradict the last display. The bound on T absorbs the additive constant.

## Verification

[check.py](check.py) counts roots directly for 510 primes in [256,4096] and 31 in [8192,8500]. It tests six smaller scales and enumerates all subsets of two 12-prime families, including subsets above the truncation threshold. It also checks the rational group constants exactly. These [finite tests](independent.log) check ingredients of the proof at accessible scales.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 6 modules and 17 matching named axiom reports. The [kernel replay](kernel.log) checked all 25 declarations, including 23 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md) and [Anagallis](../2026-12-27-anagallis/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AnagallisComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
