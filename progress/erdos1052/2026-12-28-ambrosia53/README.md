# A distinct root above 2^107 for each cyclotomic index

Assume FiveNoFive.Data n S, ν₂(n) ≥ 17, oddCost S (sourceForest n S 2) = 13 and kdnM n S = 60. For each repeated prime s in S, write aₛ = νₛ(n) and let bₛ be its odd part. The previous result [Amaranth53](../2026-12-28-amaranth53/README.md) gives at most 18 ordinary outside roots.

[abx_complete](Ambrosia53Complete.lean) bounds the sum of the divisor counts of the five bₛ by the number of ordinary outside roots strictly above 2^107. In particular **abx_strict** proves the sum is at most 17 if any ordinary outside root is at most 2^107. If the sum is greater than 17 then **abx_high** puts every root above that threshold. The result allows 18 roots in total.

## Why large primes are necessary

For each s consider the indices d dividing 2aₛ but not aₛ. There are exactly as many such indices as divisors of bₛ. If 2^k divides aₛ then 2^(k+1) divides d, since the complementary divisor of 2aₛ must be odd. Thus φ(d) is at least 2^k. The [degree argument](Ambrosia53Degree.lean) bounds the absolute value of the cyclotomic factor Φ_d(s) strictly above (s−1)^φ(d), hence above 2^2048 using the five exponent levels. At s = 17 the lower estimate uses 16^512 = 2^2048.

The [factorization argument](Ambrosia53Supply.lean) shows that each factor is squarefree and that its odd prime divisors are ordinary outside roots. Even counting 2, the factor has at most 19 prime divisors. If they were all at most 2^107, their product could be at most 2^2033. Each factor therefore supplies a prime above 2^107. An earlier uniqueness lemma prevents two different pairs (s,d) from supplying the same prime. The resulting injection proves the count.

## Verification

The [independent arithmetic check](check.py) evaluates the five power bounds and checks a finite sample of totient inequalities. The [recorded calculation](independent.log) is separate from the general proof in Lean.

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with `Amaryllis53Complete` and its dependencies on `LEAN_PATH`. Keep the predecessor packages available for the arithmetic check.

The [kernel replay](kernel.log) checked 17 declarations including 17 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.

