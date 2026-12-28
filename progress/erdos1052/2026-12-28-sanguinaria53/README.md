# Both surviving prefixes contain 5,323

[Theorem sgn_complete](Sanguinaria53Complete.lean) assumes `FiveNoFive.Data n S`, S = {11, 17, 19, 53, 79}, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 12`. Write O = `kdnOutside n S false` and V for the [17 members of O below 4,663](../2026-12-28-salvia53/README.md). The set W = V ∪ {5,323} is always contained in O. The entire prefix below 6,277 and the number of larger primes have only the following possibilities.

| Task | Members of O below 6,277 | Total size of O | Members at or above 6,277 |
| --- | --- | --- | --- |
| 1283 | W ∪ {4,663} | 37 to 40 | 18 to 21 |
| 2453 | W | 37 to 42 | 19 to 24 |

Including 5,323 costs two powers of two since 5,324 is divisible by four. Including 4,663 costs another three. Applying the previous subset bound to these one or two primes gives the upper limits of 42 and 40. The lower limit of 37 holds in both cases.

## Coverage of H

The [independent check](check.py) reconstructs all 8,811 starting states of H and accounts for each occurrence. The eight excluded branches are rooted at 985, 1284, 1286, 1518, 1623, 2454, 2456 and 2562. They cover 6,008 starting states. The two remaining paths have 637 and 2,166 starting states respectively. The split and unsplit traversals agree on 32,276 states and 6,607 interval scans. See the [arithmetic log](independent.log).

The 452 decisions bring group 13 to 2,859 of 4,027. Neither of the two remaining cases is proved to occur. The cost-12 exclusion remains open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 497 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 627 declarations including 598 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Salvia53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-phlox53`, `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
