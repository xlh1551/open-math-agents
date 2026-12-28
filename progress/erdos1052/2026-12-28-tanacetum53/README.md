# A lower bound of 59 on the dyadic index at binary odd cost thirteen

Assume `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n` and `oddCost S (sourceForest n S 2) = 13`. The [main theorem](Tanacetum53Complete.lean) `tcx_complete` gives the following restrictions on the binary source forest.

* The charges at 17 and 19 are at most seven and six respectively.
* The dyadic index `kdnM n S` is at least 59. If the exponent of 11 in n is two, the index is at least 60 and the charge at 11 is at most one.
* At index 59 the exponent of 11 differs from two. In coordinate order 11, 17, 19, 53, 79 the charge vector is (1, 3, 6, 2, 1) or (1, 7, 2, 1, 2). Both cases force 7, 31, 43, 67, 157 and 607 into `lotChosen n S`.

The two endpoint cases and the feasibility of cost thirteen remain open.

The proof combines [positive charge at 79](../2026-12-28-swertia53/README.md), the [charge bound at 11](../2026-12-28-succisa53/README.md) and [the earlier index restriction](../2026-12-28-spiraea53/README.md). It checks [17 groups](Tanacetum53Rows.lean) covering 63 masks against the catalogue below 22,000, using the plain filter with three continuation steps. The independent calculation counts 83,839 visits, 1,086 leaves, 1,497 continuation states, 157 scans and 22,918 smooth products.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 38 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 97 declarations including 77 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Swertia53Complete` and its dependencies on `LEAN_PATH`. The [independent calculation](check.py) uses pinned files in the adjacent `2026-12-28-selago53` and `2026-12-28-statice53` directories and the transfer module in `2026-12-28-swertia53` in both modes. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
