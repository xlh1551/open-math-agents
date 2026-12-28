# Two tests for the remaining prime factors

For Erdős 1052, take the support S = {11,17,19,53,79}, assume `FiveNoFive.Data n S` and ν₂(n) ≥ 17, and consider binary odd cost 12. [Nigella53](../2026-12-28-nigella53/README.md) leaves a smaller search after choosing the outside primes below 22,000. Each feasible choice has j units of cost left, a current product r and a target U. At this point j includes the eleven reserved slots.

The theorem [`olv_complete`](Olive53Complete.lean) gives a group for the actual charge vector on which the new rejection test must return false. Consequently a kernel decision that the test returns true for every group with a given vector excludes that vector. This package proves the general implication. It also preserves the same group for further tests.

## Why the integer calculations suffice

[The fraction lemmas](Olive53Ratio.lean) represent U/r by v/u after cancelling common factors. The denominator of U/r is at most u. A smaller u can make a previously unavailable estimate apply. The representation also updates exactly when a new prime p enters the product.

For each of [eight pairs](Olive53Tier.lean) (k,H), choose a positive integer R and check

    u · R^max(j−k,0) ≤ 2^H.

If this holds, the [large-prime estimate](../2026-12-28-kerria53/Kerria53Tail.lean) requires more than k remaining primes and forces at least k+1 of them to be at least R. This rules out j ≤ k. Otherwise let c = j−k−1 and L be the lower bound for remaining primes. When R ≥ L, c ≤ L+1 and k+1 ≤ R, a feasible choice must satisfy

    ((L+1−c)/(L+1)) · ((R−k−1)/R) ≤ (v/u) · (1+2⁻⁵⁰⁰).

The executable test rejects on a strict violation. The proof validates the power bound for the chosen R directly and works at later stages of the search as well.

## Verification

The [arithmetic check](check.py) reads the level list, tests the denominator thresholds and compares integer and rational inequalities at equality and adjacent values. It also checks exact ratio updates. These examples are independent of the Lean proof. The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340.

The [audit](audit.py) checked 12 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 28 declarations including 17 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Nigella53Complete` and its dependencies on `LEAN_PATH`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
