# Joining the 42-key continuation into a complete branch

[Task 427](Poppy53Complete.lean) proves the high-group path with choices `11111110101110011010010111001` in chronological order. It lies under case A of [the three possible small-prime sets](../2026-12-28-phlox53/README.md). The result rules out this particular extension of A. The other extensions still require proof.

The subtree uses every task from 39 through 427 exactly once. Four come from [Perilla](../2026-12-28-perilla53/README.md) and 46 from [Petunia](../2026-12-28-petunia53/README.md). In particular [task 342](Poppy53M004.lean) uses the earlier continuation at 341 with its 42 direct dependencies. Of the 339 new tasks, 11 are full-key decisions, 164 are path decisions and 164 join siblings. This brings the verified total to 447 of 4,027 tasks.

The [arithmetic check](check.py) reconstructs the dependency tree, tests the ordered keys at their use sites and compares the split calculation to a direct traversal starting at 427. Both visit 16,203 states and 1,856 scans from 295 starting states. See the [totals](independent.log). The common lower bound remains 12.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 357 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 409 declarations including 398 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Primrose53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-phlox53`, `2026-12-28-petunia53`, `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
