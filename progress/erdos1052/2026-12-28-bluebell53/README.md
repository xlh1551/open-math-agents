# At most ten divisor indices at index 60

Assume `FiveNoFive.Data n S`, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 13`. Write uₛ for the odd part of νₛ(n) and B for the sum of the five divisor counts τ(uₛ). At index 60 the repeated bases are 11, 17, 19, 53 and 79.

The target [blb_complete](Bluebell53Complete.lean) is **B ≤ 10 at index 60**. Its companion `blb_raise` gives index at least 61 when B ≥ 11. The argument leaves open index 60 with B ≤ 10.

## Counting the same prime just once

Suppose B ≥ 11. For each divisor index choose one root exceeding 2¹⁰⁷. These chosen roots are distinct. Let U be the union of the roots and the ordinary primes at least 2¹⁰⁷. Write E for the number of qualifying indices outside the five dyadic ones.

A qualifying index supplies either another root or an ordinary prime at least 2¹⁰⁷ dividing q + 1, where q is its chosen root. To see why the latter prime must be large, suppose there were no such prime. The ordinary divisors of q + 1 are disjoint from all roots. After allowing for the chosen roots there are at most 44 ordinary prime divisors, at most 11 reaching 2²⁴ and at most 10 reaching 2²⁷. The [bound on q + 1](Bluebell53Shift.lean) is a power of two with exponent at most

    145 + 24 · 44 + 3 · 11 + 80 · 10 = 2034.

Even twice this power is smaller than the lower bound 2²⁰⁴⁸ for the index factor. The [extra primes](Bluebell53Spare.lean) are distinct, so B + E + 5 ≤ |U|.

## Why twenty places are impossible

Assume |U| ≥ 20. Every member reaches 2²⁷. The [search](Bluebell53Search.lean) processes a catalogue below 58,000 and then considers the least remaining prime. That same minimum must satisfy two upper bounds, one for the remaining members of U and one for the eleven primes reaching 2¹⁰⁷.

During a nonempty scan the candidate is smaller than 2¹⁰⁷. It can belong to U only as a root, hence only if it exceeds 2²⁷ and is 1 modulo 3072. The [update](Bluebell53State.lean) reduces the required number of remaining members by at most one in this case. It preserves the requirement of eleven high primes throughout. The [ordered proof](Bluebell53Ordered.lean) follows the true minima to show why the search cannot discard a valid configuration.

The [partition](Bluebell53Route.lean) has one test for ordinary starting cases and 24 for the three largest cases. Eight tests split on the first minimum. For four values of that minimum, sixteen tests split on the second instead. The [coverage proof](Bluebell53Checks.lean) applies to every path, including values outside the numerical sample.

Thus |U| ≤ 19 and E ≤ 3. By the local divisor bound of Bellflower53 and the prime multiplicity bound of Begonia53, 3B ≤ 15 + 5E ≤ 30. This contradicts B ≥ 11.

## Reproduction

The [independent checker](check.py) reconstructs the catalogue by trial division and evaluates the two interval bounds with exact rational arithmetic. The [numerical log](independent.log) records 195 initial sizes, 1,452,937 candidate products and 717 transitions. Per-test totals include repeated ancestor scans.

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with Bellflower53Complete and its dependencies already built.

Check the [audit](audit.py) for 51 named reports against the standard axioms propext, Classical.choice and Quot.sound. Check the [kernel replay](kernel.log) for 120 declarations including 98 theorem declarations, and agreement with a clean archive build. The kernel checks the recursive definition `blbNode`. The replay excludes one compiler-generated implementation helper, `FiveSeedForest.blbNode._unsafe_rec`, which is neither a theorem nor an axiom.
