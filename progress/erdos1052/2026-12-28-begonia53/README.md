# At most twelve divisor indices at index 60

Assume `FiveNoFive.Data n S`, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 13`. At index 60, the five repeated bases are 11, 17, 19, 53 and 79. Write uₛ for the odd part of νₛ(n) and B for the sum of the five divisor counts τ(uₛ).

[The final theorems](Begonia53Complete.lean) prove **B ≤ 12 at index 60**. With just the three starting assumptions, B ≥ 13 forces the index to be at least 61. The index-60 case remains open when B ≤ 12.

## Counting prime factors with multiplicity

Suppose B ≥ 12. Let E be the number of qualifying indices outside the five dyadic indices. The union bound from Astrantia53 gives B + E ≤ 16, hence E ≤ 4. For each prime k with multiplicity e in uₛ, Azalea53 supplies a qualifying index for every power from k through k^min(e,5).

The [injection](Begonia53Powers.lean) distinguishes the bases, the primes and their positive powers. A multiplicity of five or more would alone require five places. Hence every multiplicity is at most four and the total multiplicity M across the five odd parts satisfies M ≤ E.

## Returning to the divisor count

If mₛ is the sum of the multiplicities at a single base, the formula for τ gives τ(uₛ) ≤ 2^mₛ since e + 1 ≤ 2^e for every e. The inequality a + b ≤ ab + 1 for positive integers combines these [five estimates](Begonia53Divisors.lean) into

    B ≤ 4 + 2^M ≤ 4 + 2^E.

Now B ≥ 13 would force E ≤ 3 and hence B ≤ 4 + 8 = 12.

The [independent check](check.py) enumerates all 25 unordered profiles with total multiplicity at most four. The [log](independent.log) records the patterns left at B = 12. Exactly one odd part is nontrivial, and its multiplicities are either (1,3) or (1,1,1). This description of the boundary comes from the arithmetic enumeration. The Lean theorem at the boundary is `bgn_twelve`, which bounds M by E and B + E by 16.

## Verification

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with Azalea53Complete and its dependencies already built.

The [audit](audit.py) checks 10 named reports against the standard axioms propext, Classical.choice and Quot.sound. The [kernel replay](kernel.log) checked 21 declarations including 19 theorem declarations with zero omissions. A clean archive build reproduced all reports and the kernel replay.
