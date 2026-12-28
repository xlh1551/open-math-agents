# A single prefix and at least 38 outside primes

Assume `FiveNoFive.Data n S`, S = {11, 17, 19, 53, 79}, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 12`. Let O = `kdnOutside n S false`. The [prefix theorem](Santolina53Complete.lean) fixes all members of O below 6,277. They form the set

    W = {37, 43, 73, 241, 373, 577, 607, 967, 1153, 1213, 1291, 1933,
         2311, 3001, 4027, 4597, 4621, 5323}.

[Theorem stl_thirty_eight](Santolina53ThirtyEight.lean) and the [earlier upper bound](../2026-12-28-sanguinaria53/README.md) give 38 ≤ |O| ≤ 42. There must therefore be 20 to 24 further primes.

## Fixing the prefix

The [302 decisions ending at task 1520](Santolina53Root.lean) include all 298 decisions of task 1283. This eliminates the branch containing 4,663. The split and direct searches agree on all 637 remaining starting states in that branch. Task 2453 has 2,166 starting states. The [independent check](check.py) also verifies the decomposition of all 8,811 states of H.

## Ruling out exactly 37

If there were 37 primes, let T be the six smallest beyond W and Z the remaining thirteen. Write z(q) = q/(q+1) and let d be the reduced denominator of the target ratio after accounting for W.

1. If some member of Z were below 2³¹, then absorbing that prime and T would leave a denominator bounded by d · (2³¹)⁷ ≤ 2³⁷⁷. The existing denominator bound would require at least thirteen more primes, with only twelve available.
2. The catalogue excludes 6,361 because its shift requires 3,181 in W. The first four remaining candidates are 6,277, 6,781, 6,793 and 7,207. Their product of z values together with two primes at 58,000 and thirteen at 2³¹ already exceeds the allowed upper bound. Hence five primes in T are below 58,000. A second comparison using two primes at 6,277 and four at 15,000 forces three primes in T below 15,000.
3. Now d · 15,000³ · 58,000² · (2⁷²)² ≤ 2³⁷⁷. The same denominator argument forces all thirteen primes in Z to be at least 2⁷².
4. Including z(5,323) brings the product for T into the [six-factor interval](../2026-12-28-rue53/README.md). Starting the scan at 5,323/5,324 excludes it. The [arithmetic log](independent.log) records 3,831 final integer comparisons. All comparisons use exact rationals.

Group 13 now has 3,161 of 4,027 tasks checked. The cost-12 case remains open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 330 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 483 declarations including 428 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Sanguinaria53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-sanguinaria53`, `2026-12-28-phlox53`, `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
