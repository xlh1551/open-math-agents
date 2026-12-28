# From a cost-12 forest to a finite set of tests

**Main result.** [`mlw_complete`](Mallow53Complete.lean) proves that a candidate forest on support 53 with odd cost exactly 12 gives a feasible assignment for the two numerical price tests. It retains the actual selected primes and proves that none of them belongs to the outside forest. [`mlw_transfer`](Mallow53Complete.lean) shows what a finite certificate must prove to use this fact.

This is a partial result for Erdős 1052. The [numerical archive](../2026-12-28-cost12/README.md) reports 309 assignments and zero outside continuations. The finite coverage and the outside search have yet to be certified in Lean. The proved uniform lower bound on odd cost remains 12.

## Normalization

Assume `FiveNoFive.Data n S`, S = {11,17,19,53,79}, ν₂(n) ≥ 17 and binary odd cost K = 12. Let b be 1 when ν₁₁(n) = 2 and 0 otherwise. The binary forest T uses the reachability construction by @tctx in Left to Solve PR #72340. Its vector v consists of the five sums of νₛ(q+1) over q in T. For the same selection as [Lotus53](../2026-12-28-lotus53/README.md), let G consist of the free terminals and E the paid terminals.

The predicate [`mlwValid`](Mallow53Data.lean) imposes the branch-specific catalogues on G and E, a vector sum of 12, a ratio strictly below 1, the five charge budgets on E, equality at 11 in the low branch and the two normalized comparisons below. Free terminals contribute zero to every support charge.

Set M = ∏ sᵢ^vᵢ, m = bit length of M, ρ = 2^(m+1)/(3M), δ = 1 + 2^(-30), a = 14001/14000 and C = (31·61/(32·62))^b. Use the [outside prices](../2026-12-28-laurel53/README.md) w and discounts Dᵦ, and the [binary factors](../2026-12-28-lilac53/README.md) y, d and rates aₛ. Define

    Uᵦ = (2/3) δ (1 + 1/11^(6−4b)) (1 + 1/17^8)^4
    μ(v) = ∏ aₛᵢ^vᵢ
    τ = y(131071) y(524287) (1 − 1/805306368).

The [outside proof](Mallow53Outside.lean) and [binary proof](Mallow53Binary.lean) express the tests with starting factors determined by b, v and G. The remaining choice E then contributes a product of individual factors.

    O = a^(16+6b) (1 − 11/2^23) C ρ ∏_{q∈Dᵦ} w(q) / (a^m Uᵦ ∏_{q∈G} w(q))
    B = τ ∏_{q∈G} y(q) / (μ(v) ρ δ)

    O ∏_{q∈E} 1/w(q) ≤ 1
    B ∏_{q∈E} y(q) d(q) ≤ 1.

## What remains

For each branch, let rows(v) be a list of forbidden sets. It is enough to show that every feasible assignment has some A in rows(v) with A ⊆ G ∪ E. The transfer theorem then supplies an A disjoint from the whole outside forest. This allows many assignments to share a single outside proof, because forbidding fewer primes permits more outside choices.

An exact arithmetic check of the recorded assignments gives 66 inclusion-minimal sets in the low branch and 56 in the high branch, spanning 11 vectors per branch. Two steps remain to exclude K = 12.

1. Certify coverage of **all** feasible assignments by these sets, including the cases discarded early in the enumeration.
2. Certify that no compatible outside forest exists for each group. The [denominator and interval bounds](../2026-12-28-kerria53/README.md) restrict each new prime.

## Verification

The [independent check](check.py) compares both normalized ratios to their original values using exact fractions and verifies containment for the saved records only. It checks the hashes of the two numerical inputs in the adjacent `2026-12-28-cost12` directory. These records are external to the Lean proof.

The [audit](audit.py) checks 17 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) checked 28 declarations including 25 theorem declarations with zero omissions. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Keep the numerical directory alongside this one. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Lotus53Complete` and its dependencies on `LEAN_PATH`. The local runs used compact earlier proofs and repeated the new build and kernel replay from the unpacked archive.
