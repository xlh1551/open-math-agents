# Counting additional primes at index 60

Assume `FiveNoFive.Data n S`, ν₂(n) ≥ 17, `oddCost S (sourceForest n S 2) = 13` and `kdnM n S = 60`. The repeated bases are 11, 17, 19, 53 and 79. Write B for the sum of the divisor counts of the odd parts of their exponents in n.

[Angelica53](../2026-12-28-angelica53/README.md) gives B ≤ 15. Let E count the qualifying indices outside the five dyadic ones. The new theorem [ant_complete](Anthemis53Complete.lean) proves **2B + min(3, E) ≤ 30**. In particular, B = 15 would require E = 0. The [counting argument](Anthemis53Spare.lean) applies to any set of qualifying cyclotomic indices. Each adds one place to the two counts used in Angelica53. This includes all five dyadic indices, extending the earlier result to base 17.

## The estimate for q+1

For B ≥ 14, at least 14 roots already occupy places among the ordinary outside primes, and every root is above 2^24. No root can occur as an ordinary prime divisor of q+1 when q is itself a root. The total budget of 55 therefore leaves at most 41 such divisors. [Abelia53](../2026-12-28-abelia53/README.md) bounds the number at or above 2^24 by 22 before removing those 14 roots, leaving at most eight.

Suppose no support prime has its seventh power dividing q+1. The support contributes at most (2^24)^6 because the product of the five bases is 14,876,411. The prime 2 occurs once. The ordinary prime divisors also occur once. If all of them are below 2^107, the [shift estimate](Anthemis53Shift.lean) gives

    q+1 ≤ 2^(1 + 6·24 + 41·24 + 8·107) = 2^1985.

The estimate deliberately charges 24 bits for every ordinary divisor before allowing another 107 for each of the larger ones.

## Which indices count

For a factor F, `antQualifies` requires that whenever F = q or F = 2q for odd q, no support prime has its seventh power dividing q+1. If the factor has just one odd prime divisor q, squarefreeness forces one of these two forms. Since F exceeds 2^2048, the shift estimate forces a large ordinary child. With two or more odd prime divisors, the factor supplies a second root directly.

Every index already has a chosen large root, counted once in each of two sets. An extra root determines its index, and a large ordinary child determines its parent and hence its index. Thus a set of N qualifying indices gives

    2B + N ≤ 18 + 17 = 35     when B ≥ 14.

[The dyadic proof](Anthemis53Dyadic.lean) handles all five bases using 456 modular tests and also bounds the odd part of each exponent by a strict cutoff of 2^18. Five qualifying indices alone still allow B = 15. A sixth would force B ≤ 14, and eight would force B ≤ 13. [The final module](Anthemis53Complete.lean) states the resulting constraints. The index-60 case remains open.

## Verification

The [independent checker](check.py) verifies the support product, size estimates, height limits and all dyadic cases. Its [output](independent.log) includes the 19 possible levels for base 17.

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with Angelica53Complete and its dependencies already built.

The [audit](audit.py) checks 18 named reports against the standard axioms propext, Classical.choice and Quot.sound. The [kernel replay](kernel.log) checked 41 declarations including 38 theorem declarations with zero omissions. A clean archive build reproduced all reports and the kernel replay.
