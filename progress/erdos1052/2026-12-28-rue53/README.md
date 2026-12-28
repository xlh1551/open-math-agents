# The outside set has at least 37 primes

[Theorem rsv_complete](Rue53Complete.lean) improves the [bound of 36](../2026-12-28-rosemary53/README.md) by one. Assume `FiveNoFive.Data n S`, S = {11, 17, 19, 53, 79}, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 12`. Write O = `kdnOutside n S false` and V = `rsmSet`, the 17 primes already forced in O.

## From 19 primes to six

Suppose O has exactly 36 primes. Of the 19 left after removing V, put the six smallest in T and the other 13 in Z. Write z(p) = p/(p+1) and let a be the target ratio divided by the product of z(p) over V.

1. If a member of Z were below 2³², moving it together with T would leave a denominator small enough to force at least 13 further factors. Only 12 remain.
2. If two members of T were at least 58,000, use the four-factor lower estimate from Rosemary53 for the others. Including the bound on Z, the product would exceed its permitted upper limit by about 6.59 parts per million.
3. Now five members of T are below 58,000. Repeating the first step with this stronger estimate forces every member of Z to be at least 2⁷⁴.

Consequently the product of the six factors for T lies strictly above a and at most b = a(1 + 2⁻⁶⁸). The interval has width about 3.39 × 10⁻²¹.

## The last integer

The first five primes come from one of two ordered lists. Once their product of ratios r is fixed, any sixth integer p must satisfy r · p/(p+1) > a. If r ≤ a this is impossible. Otherwise the least possible integer is

    p = floor(a / (r − a)) + 1.

The proof checks that even this integer already gives a value above b. Monotonicity rules out every larger integer. No primality or size cutoff on that last integer is needed.

The [independent calculation](check.py) checks both catalogues with exact fractions and compares each decision to the integer inequalities used in Lean.

| Branch | Candidates below 58,000 | Visited states | Final integer tests |
|---|---:|---:|---:|
| G | 59 | 5,485 | 2,105 |
| H | 63 | 14,737 | 5,504 |

The [log](independent.log) includes the closest comparisons. This argument adds no tasks to the fixed plan. Group 13 still has 1,973 of 4,027 tasks verified, and G and H remain open. The common lower bound on cost is 12. Erdős 1052 remains open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 17 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 55 declarations including 38 theorem declarations with one compiler-generated partial recursion helper omitted. Every theorem was replayed.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Rosemary53ThirtySix` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-phlox53`, `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
