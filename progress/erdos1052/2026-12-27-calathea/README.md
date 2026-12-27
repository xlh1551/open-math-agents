# A subexponential exponent in the odd cost

Assume `FiveNoFive.Data n S` with e = ν₂(n) ≥ 17, where S is {11, 17, 19, 41, 79} or {11, 17, 19, 53, 79}. Let K count all factors from S, with multiplicity, in the product of q+1 over the ordinary binary forest. Put h = ⌊log₂ K⌋.

For K ≥ 2¹⁶, [clt_complete](CalatheaComplete.lean) gives a prime p with 31 ≤ p ≤ e, p ≡ 1 modulo 6, `ArnSeed n S p` and composite U(p) = (2^p+1)/3. There is an integer m ≥ 1 such that

**e ≤ p^m and m^h ≤ 2^(25K).**

For K ≥ 2¹²⁸ the same m satisfies **m^h ≤ 2^(10K)**. The explicit bound in [clt_explicit](CalatheaComplete.lean) replaces m by 2^(⌊25K/h⌋+1), or 2^(⌊10K/h⌋+1) in the latter range. The exponent of p therefore grows at most as **2^O(K/log K)**. This improves the asymptotic dependence on K. The [earlier bound](../2026-12-27-bouvardia/README.md) is preferable at many smaller costs.

These are relative size bounds. The prime p need not divide e, and neither K nor p has been bounded absolutely. Erdős 1052 remains open.

## An estimate for every parameter

For any natural d, put B = 11·79^d and b = 8d+7. [clt_result](CalatheaResult.lean) produces a prime as above and its unique [passing set](../2026-12-27-asclepias/README.md) of cost z. There is a positive integer m with

**e ≤ p^m and m^d ≤ 2^(K−z+d(B+b)).**

There is no lower threshold on K for this statement. [Avena](../2026-12-27-avena/README.md) supplies z ≥ 3.

## The proof

Write T(c) for the forest seeded by U(c), and C(c) for its odd cost. For a set of ordinary primes W, put R(W) = ∏_{q ∈ W} q/(q+1). The unitary perfect identity gives 1/2 as the product of q^v/(1+q^v) over **all** prime powers exactly dividing n. Each factor is at most one and every ordinary prime has exponent one. Hence [Ratio](CalatheaRatio.lean) gives 1/2 ≤ R(W) ≤ 1. Define

**P(c) = C(c) + d·(⌊2B·(1−R(T(c)))⌋ + min(c,b)).**

The [integer part](CalatheaScore.lean) is between 0 and B. Each of the following two changes adds at least d to P.

* For a proper divisor u of c with u ≥ 13, extend T(u) by the forest of G = U(c)/U(u). Set L = 1.
* At a prime step c = 5u+2 with U(c) prime, use the forest of G = (2^(5u)+1)/(11·(2^u+1)). Set L = 11.

The [two applications](CalatheaStrict.lean) use earlier results on disjoint forests and the positivity of the additional cost. If u < b, the minimum term increases. If the added forest has cost at least d, the ordinary cost suffices. In the remaining case put A = 2^u ≥ B. The two factorizations each give

**(A+1)·Y = A·2^k+1, Y = L·G.**

The [balance equation](CalatheaLoss.lean) gives R of the additional forest as Y/(2^j·P₀), where P₀ is L times the odd payment. The bound on the cost gives 1 < P₀ ≤ B and P₀ is odd. Since the ratio is at most one, [integer rounding](CalatheaBase.lean) gives BY + 2^j·P₀ ≤ B·2^j·P₀. Thus the additional factor is at most 1−1/B. The product before attachment was at least 1/2, so the drop in R is at least 1/(2B). The floor in P increases by at least one. This proves the [required increment](CalatheaAttach.lean) in all cases.

Along a [divisor chain](CalatheaChain.lean) down to a largest prime factor v of u, one obtains u ≤ v^k for a positive k. The cost difference including the prime step is at least dk. If v ≤ p^x, then c ≤ p^(kx+1). The inequality (kx+1)^d ≤ x^d·2^(dk) controls the change of exponent in [Descent](CalatheaDescent.lean). The [outer chain](CalatheaTop.lean) pays d(k−1) and only multiplies the exponent by k. This gives the parameter estimate.

## Choosing d

[Scale](CalatheaScale.lean) sets d = ⌊(h−8)/8⌋. For h ≥ 16 this is positive. Since d(B+b) ≤ 2^(8d+4), the additional term is at most K/16. We have h ≤ 23d in this range and h ≤ 9d when h ≥ 128. The two constants follow from 23·17/16 < 25 and 9·17/16 < 10.

The [independent tests](check.py) check rounding, growth and the choice of d, including both endpoints of [dyadic intervals](independent.log) through h = 1024. The Lean proofs do not use the samples.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 12 modules and 29 matching named axiom reports. The [kernel replay](kernel.log) checked all 95 declarations, including 90 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md) and [Bouvardia](../2026-12-27-bouvardia/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With BouvardiaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
