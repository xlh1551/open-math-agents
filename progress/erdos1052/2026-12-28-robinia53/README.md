# The last branch of case E

Assume `FiveNoFive.Data n S`, S = {11, 17, 19, 53, 79}, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 12`. Write O = `kdnOutside n S false`. The [classification](Robinia53Complete.lean) narrows [case E](../2026-12-28-ranunculus53/README.md) to a single path F.

If 631 belongs to O, then O has at least 37 elements. Its members below 6277 are exactly

    37, 43, 73, 241, 373, 577, 631, 967, 1153, 1291, 1801, 1933,
    2311, 2887, 3001, 4027, 4597, 4621, 5323.

In particular, 4663, 5167, 5503 and 5623 are absent. See `rbn_complete`. If 631 is absent, case A still gives at least 32 elements. The remaining decisions in `rbn_pending` are tasks 2750 for A and 3817 for F.

## Proof

Starting at E, each of the following decisions excludes one child. The other child continues the path.

| Prime | Task excluding the alternative | Required in O |
|---:|---:|:---|
| 4663 | 3475 | No |
| 5167 | 3516 | No |
| 5323 | 3874 | Yes |
| 5503 | 3820 | No |
| 5623 | 3818 | No |

The seven decision modules add 5 keys, 167 paths and 162 joins. The [independent check](check.py) reconstructs all 6,904 initial states of E, accounting for multiplicities. The five excluded branches contain 5,043 states and F contains 1,861. The split search on the excluded branches agrees with an uncut traversal on all 22,423 visited states and 4,016 interval scans.

To prove the count, suppose that O has at most 36 elements. Removing the 19 known elements leaves at most 17. The denominator bound forces at least 13 of these to be at least 2³⁹. The only possible remaining primes below 6793 are 6277, 6361 and 6781. Using `rnc_price` for these three and one further slot at 6793 gives a lower bound for the product of p/(p+1) that exceeds the allowed upper bound. The [exact arithmetic check](independent.log) gives a margin of about 4.78 parts per million.

The fixed group 13 plan has 1,367 verified tasks out of 4,027. The common cost bound remains 12.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 366 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 430 declarations including 422 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Ranunculus53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-phlox53`, `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
