# Excluding case D and raising the count in case E to 36

Assume `FiveNoFive.Data n S`, S = {11, 17, 19, 53, 79}, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 12`. Write O = `kdnOutside n S false`. [The classification](Ranunculus53Complete.lean) now has two alternatives.

| Case | Exact elements of O below the cutoff | Cutoff excluded | Minimum size of O | Open task |
|---|---|---:|---:|---:|
| A | 37, 43, 73, 241, 373, 577, 607, 967, 1153, 1213 | 1,214 | 32 | 2750 |
| E | 37, 43, 73, 241, 373, 577, 631, 967, 1153, 1291, 1801, 1933, 2311, 2887, 3001, 4027, 4597, 4621 | 4,663 | 36 | 3877 |

In particular, if 631 is outside then 3343 and 3391 are both absent from O. The second row improves the bound of 34 for that branch. See `rnc_cases` for the paired alternatives, `rnc_pending` for the two decisions and `rnc_complete` for the consequences of 631.

## Proof

[Task 3237](Ranunculus53Root.lean) rules out D, the other possibility with 631 in [Quince53](../2026-12-28-quince53/README.md). The subtree has 212 tasks. Of those, 31 were verified in [Pyrethrum53](../2026-12-28-pyrethrum53/README.md). The five decision modules add 4 keys, 88 paths and 89 joins. The [independent check](check.py) compares the split traversal against an uncut search on all 4,966 starting states. They agree on the multiset of starting states and on 16,732 states and 2,370 interval scans.

For E the [count argument](Ranunculus53Count.lean) assumes at most 35 outside primes. Removing the 18 known primes leaves at most 17. The reduced denominator bound forces at least 13 of those to be at least 2⁴¹. Of the other four, only 4663 could be below 5167. Even the lower bound for their product of p/(p+1) makes the full product exceed the permitted upper bound. The [arithmetic log](independent.log) reports the strict margin, approximately 8.80 parts per million.

The fixed group 13 plan now has 1,033 verified tasks out of 4,027. Both A and E are still open. The common cost lower bound remains 12.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 205 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 246 declarations including 242 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Quince53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-pyrethrum53`, `2026-12-28-phlox53`, `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
