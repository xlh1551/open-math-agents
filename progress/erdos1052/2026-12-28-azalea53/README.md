# Counting prime powers through degree five

Assume `FiveNoFive.Data n S`, ν₂(n) ≥ 17, `oddCost S (sourceForest n S 2) = 13` and `kdnM n S = 60`. The support is {11, 17, 19, 53, 79}. Write νₛ(n) = 2^t uₛ with uₛ odd.

[The theorem axj_power](Azalea53Complete.lean) gives a qualifying index outside the dyadic indices for each prime power k^a dividing uₛ with 1 ≤ a ≤ 5. The case a = 1 is [Aster53](../2026-12-28-aster53/README.md). For a ≥ 2 we have k² ≤ k^a ≤ uₛ < 2^18, hence k < 512, and

    acnWeight s · 2^t · k^a ≤ 511705088 · 1024.

The [square table](Azalea53Table.lean) and [higher powers](Azalea53Higher.lean) apply that bound separately to each degree. For x = s^(2^t) and every support prime p, they exclude divisibility by p^7 of

    x^(k^a) + x^(k^(a−1)) + 2.

The prime-power identity of Aster53 transfers this exclusion to the corresponding cyclotomic factor. The [independent calculation](check.py) uses integer division to bound each prime, then raises the previous residue to k for each successive power. The [log](independent.log) counts 775, 213, 100 and 57 admissible triples for degrees two through five, covering 5,725 residue tests. A bound on the total number of such indices still needs a separate counting argument.

## Verification

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with Astrantia53Complete and its dependencies already built.

The [audit](audit.py) checks 7 named reports against the standard axioms propext, Classical.choice and Quot.sound. The [kernel replay](kernel.log) checked 36 declarations including 34 theorem declarations with zero omissions. A clean archive build reproduced all reports and the kernel replay.
