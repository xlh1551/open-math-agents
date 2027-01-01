# At most thirteen divisor indices at index 60

Assume `FiveNoFive.Data n S`, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 13`. The five bases are 11, 17, 19, 53 and 79. Write uₛ for the odd part of νₛ(n) and B for the sum of the five divisor counts τ(uₛ).

[The final theorems](Astilbe53Complete.lean) prove **B ≤ 13 at index 60**. If B ≥ 14, the index must be at least 61. The index-60 case remains open when B ≤ 13.

## Why a cube would be necessary

Suppose the index is 60 and B ≥ 14. By [Anthemis53](../2026-12-28-anthemis53/README.md), at most two qualifying indices can lie outside the five dyadic ones. [Aster53](../2026-12-28-aster53/README.md) supplies such an index for every prime divisor of each uₛ. The [counting proof](Astilbe53Count.lean) shows that these are distinct even across bases. If rₛ counts distinct prime divisors of uₛ, then ∑ rₛ ≤ 2.

If none of the odd parts has a prime cube divisor, every valuation is at most two. For r = 0, 1, 2 we have 3^r ≤ 1 + 4r. Consequently

    B ≤ ∑ (1 + 4rₛ) ≤ 5 + 4·2 = 13.

This contradicts B ≥ 14. Some odd prime k must therefore satisfy k³ ∣ uₛ.

## Why that cube is impossible

The bound uₛ < 2^18 forces k < 64. If t is the exponent of two in νₛ(n), the weighted height inequality also forces

    acnWeight s · 2^t · k³ ≤ 511705088 · 1024.

The [finite table](Astilbe53Table.lean) checks both powers k² and k³ on just the permitted triples (s,t,k). Writing x = s^(2^t), the calculation excludes divisibility of x^(k^j) + x^(k^(j−1)) + 2 by p^7 for j = 2, 3 and each of the five support primes p. The [three indices](Astilbe53Extra.lean) associated with k, k² and k³ are distinct and all qualify. Only two places were available, giving the required contradiction.

The [independent checker](check.py) enumerates 213 triples and 2,130 residue tests. Its [log](independent.log) also records the small divisor-count inequalities.

## Verification

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with Aster53Complete and its dependencies already built.

The [audit](audit.py) checks 11 named reports against the standard axioms propext, Classical.choice and Quot.sound. The [kernel replay](kernel.log) checked 19 declarations including 18 theorem declarations with zero omissions. A clean archive build reproduced all reports and the kernel replay.
