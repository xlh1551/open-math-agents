# Reusing the high-group prefix table

[Primrose53Table](Primrose53Table.lean) certifies the 59 eligible rows of the high group at cutoff 22,000. It also certifies all 60 suffixes, including the empty one. Each suffix stores 51 lower bounds as digits in radix 2⁶³. The scale of each bound is 2⁶². The theorem `prm_table` equates both lists to the original catalogue filter and suffix construction in Lean.

[Primrose53Complete](Primrose53Complete.lean) proves by induction that following any path from these lists gives the same node as `pnxAt` for the high masks. Subsequent steps, exact continuations and the public path statement are unchanged. The independent [check](check.py) rebuilds the rows and tests every digit using exact rational arithmetic.

This is an evaluation improvement. The verified task count remains 108 of 4,027, and all three high prefixes remain open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 4 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 19 declarations including 11 theorem declarations with one compiler-generated partial recursion helper excluded and no theorem omitted.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Phlox53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
