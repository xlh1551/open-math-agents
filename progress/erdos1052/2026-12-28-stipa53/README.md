# A unique candidate vector when the charge at 11 is three

Under `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n`, binary odd cost thirteen and charge three at 11, [stpa_complete](Stipa53Complete.lean) forces the vector (3, 3, 4, 1, 2) at dyadic index 58. Coordinates are ordered by 11, 17, 19, 53 and 79. The set `lotChosen n S` must contain 7, 31, 37, 43 and 67.

[Stellaria53](../2026-12-28-stellaria53/README.md) had left two possibilities. To rule out the other vector (3, 3, 3, 3, 1), this package checks high group 78 using the restricted catalogue below 22,000. The [first batch](Stipa53Part00.lean) begins a partition of 89 paths in thirteen batches. Each uses three continuation steps with the plain filter. The final proof joins the paths, applies the transfer to the actual mask and checks the five required keys in each remaining mask.

The independent arithmetic check counts 238,421 visits, 7,694 leaves, 10,081 continuation states, 719 scans and 99,574 products. This leaves the feasibility of the last pair open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 22 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 43 declarations including 39 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Stellaria53Complete` and its dependencies on `LEAN_PATH`. The [independent calculation](check.py) uses pinned files in the adjacent `2026-12-28-selago53` and `2026-12-28-myrtle53` directories in both modes. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
