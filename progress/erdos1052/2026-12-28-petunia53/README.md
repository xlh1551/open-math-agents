# A 42-key continuation and two independent decisions in group 13

The [remaining row](../2026-12-28-penstemon53/README.md) has charge vector (0,4,3,3,2) on {11,17,19,53,79}. These four modules use the [high residue test](../2026-12-28-perilla53/README.md). They verify 48 more tasks, bringing the total to 52 of the 4,027 in the group 13 plan. The empty prefix remains open and the common cost bound is 12.

[Large](Petunia53Large.lean) proves path 2440 and continuation 1916 independently. These have the largest estimated weights in their respective classes among tasks without dependencies. The path fixes 39 choices and leaves 166 starting states. [First](Petunia53First.lean) and [Second](Petunia53Second.lean) prove tasks 296–327. [Complete](Petunia53Complete.lean) completes the subtree through task 341, which uses 42 earlier results directly. Together the 46 tasks in this subtree use 45 exact key matches, each in one place.

The [independent check](check.py) compares the original arithmetic search at 341 with the sum of its separate parts. A match requires the same recursion depth, lower bound, budget, numerator and denominator, and ordered list of available children. Counts include all descendants, with each reused result counted once.

| Task | States | Scans | Original products | After the residue test |
| --- | ---: | ---: | ---: | ---: |
| 1916 | 252 | 27 | 33,334 | 20,312 |
| 2440 | 541 | 141 | 26,068 | 20,993 |
| 341 | 2,720 | 65 | 323,263 | 182,750 |
| Total | 3,513 | 233 | 382,665 | 224,055 |

The Lean theorems use kernel decisions. The arithmetic counts describe the search and provide a separate check.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 48 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 143 declarations including 96 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Perilla53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
