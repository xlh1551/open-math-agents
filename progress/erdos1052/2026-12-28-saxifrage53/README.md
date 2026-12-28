# The next outside prime is 6,277

Assume `FiveNoFive.Data n S`, S = {11, 17, 19, 53, 79}, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 12`. Write O = `kdnOutside n S false`.

[Theorem sxf_complete](Saxifrage53Complete.lean) determines the 19 members of O below 7,207. They are the [18 primes below 6,277](../2026-12-28-santolina53/README.md) together with 6,277. There are 19 to 23 further primes.

## Why the earlier prefix matters

The shift 6,278 equals 2 × 43 × 73. Once 73 has been used, its own child 37 is two levels below the new prime. The proof of `sxf_exact` retains the already established subset of O, adds the primes still available at the current node and uses the recorded ratio to prove equality with the prefix.

## Partition of task 2453

The [185 new decisions](Saxifrage53Paths.lean) close the four alternatives rooted at 2264, 2266, 2268 and 2452. The [independent check](check.py) partitions all 2,166 starting states with their multiplicities. It counts 917 newly excluded states and 166 previously checked at task 2440. Direct and split traversals of those 1,083 states agree on 17,742 search states and 3,049 interval scans. See the [arithmetic log](independent.log).

The other 1,083 starting states belong to task 2263. Group 13 has 3,346 of 4,027 decisions checked. The cost-12 case remains open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 202 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 297 declarations including 262 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Santolina53ThirtyEight` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-petunia53`, `2026-12-28-phlox53`, `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
