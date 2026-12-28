# Only two starting states remain on the high branch

Assume `FiveNoFive.Data n S`, S = {11, 17, 19, 53, 79}, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 12`. Write O = `kdnOutside n S false`.

[Theorem scb_complete](Scabiosa53Complete.lean) forces four more primes beyond the [previous 19](../2026-12-28-saxifrage53/README.md). Adding 8,053, 9,157, 9,241 and 12,553 gives exactly the 23 members of O below 12,721. There must be 16 to 19 more, for a total of 39 to 42.

## Why 38 is impossible

Suppose the total were 38. The residual ratio after the 23 fixed primes has a 164-bit denominator. Of the fifteen remaining primes, at least thirteen must reach 2⁷¹ and at least twelve must reach 2¹⁰⁰. Otherwise, moving three or four smaller factors into the denominator would leave too few primes for its size.

Select twelve at the higher threshold and one more at the lower threshold. This bounds their product of q/(q+1) tightly enough to put the last pair in the scaled [Rue interval](../2026-12-28-rue53/README.md). At least one member of the pair must lie below 58,000. For each eligible first prime the proof checks the first integer at which the pair product exceeds the lower endpoint. In every case it already exceeds the upper endpoint. The [independent check](check.py) also allows the second integer to be smaller than the first.

## Coverage

The 341 decisions close 1,081 of 1,083 starting states under task 2263. A direct traversal gives the same 29,104 search states and 4,844 interval scans as the split traversal. See the [arithmetic log](independent.log).

Task 2084 retains two starting states. Group 13 has 3,687 of 4,027 tasks checked, leaving 340 including the joins to the root. The cost-12 case remains open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 370 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 643 declarations including 528 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Saxifrage53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-phlox53`, `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
