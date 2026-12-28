# Eliminating the prefix with 631 and 1087

Assume `FiveNoFive.Data n S`, S = {11, 17, 19, 53, 79}, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 12`. Set O = `kdnOutside n S false` and F = {37, 43, 73, 241, 373, 577, 967, 1153}. Of [the three possible prefixes](../2026-12-28-phlox53/README.md), case B is impossible. [The final module](Protea53Complete.lean) proves that either of the following two alternatives must hold.

| Case | Elements of O below 1,214 | Lower bound for the size of O | Decision still needed |
|---|---|---:|---|
| A | F together with 607 and 1213 | 32 | 2750 |
| C | F together with 631 | 34 | 4004 |

In particular, 1087 cannot belong to O. Exactly one of 607 and 631 belongs to O, and 1213 occurs if and only if 607 occurs. See `ptx_complete` for these consequences and `ptx_cases` for the exact alternatives paired with their unresolved decisions.

## Exclusion and cardinalities

[Task 3021](Protea53M006.lean) closes the chronological prefix `111111011110`. The six decision modules cover 131 paths and 130 joins using the [verified prefix table](../2026-12-28-primrose53/README.md). The [independent check](check.py) recomputes the 10,372 starting states with multiplicities and verifies the partition. It also checks the rational bounds for the surviving cases. The [log](independent.log) records the exact fractions and rounded margins.

[The count proof](Protea53Count.lean) uses the fact that 73 + 1 is already divisible by 37. The uniqueness condition prevents another outside prime from using 37 in its successor. After excluding 1627, 3181 and 3253, at most eight further candidates remain between 1,214 and 3,391. If the size of O is below the stated bound, there are at most 21 further primes in A or 24 in C. In either case the denominator bound forces at least 13 of them to be at least 2²². Even assigning all eight small candidates and pricing the extra three slots in C at 3,392 gives a product strictly above the allowed upper limit.

This adds 261 tasks and brings the group 13 plan to 708 of 4,027. Cases A and C remain open. The common cost lower bound is 12 and the dyadic upper bound remains unresolved.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 291 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 338 declarations including 337 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Poppy53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-phlox53`, `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
