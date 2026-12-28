# Five possible masks at dyadic index 60

Assume `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n`, `oddCost S (sourceForest n S 2) = 13` and `kdnM n S = 60`. [Thalictrum53](../2026-12-28-thalictrum53/README.md) established the lower bound 60. The [selection theorem](Thymus53Complete.lean) `tmx_select` reduces this endpoint to the following cases. The vector gives charges at 11, 17, 19, 53 and 79 in that order. Mask numbers count from one in the original Selago53 group.

| Exponent of 11 in n | Group | Vector | Possible masks |
|---|---|---|---|
| Two | Low 23 | (0, 6, 4, 1, 2) | 27, 28, 44, 75 |
| Different from two | High 50 | (1, 6, 2, 3, 1) | 2 |

In particular, `tmx_complete` puts 7, 37, 127, 157, 271, 607 and 1087 in `lotChosen n S` on both branches. A mask gives a subset of this set. Feasibility of the remaining cases and of cost thirteen is open.

The [cover](Thymus53Rows.lean) keeps the original branch and mask through the [supplier test](../2026-12-28-teucrium53/README.md). Of 88 passing masks, 69 fall into twelve direct families and 14 into two families split across 17 and 49 paths. The [transfer](Thymus53Transfer.lean) uses the low exclusion of 31 only for the outside set. Both split families have the same ordered catalogue under the Statice and Pandanus calculations, including all child lists. The test uses a cutoff of 22,000, the base-two Fermat filter and fuel six.

The [independent calculation](check.py) reads the pinned Selago, Statice, Myrtle and Swertia inputs and the new Lean sources. It reconstructs the 88 cases, verifies the split paths and joins and repeats the arithmetic for the 83 rejected masks. The [log](independent.log) records 160,834 prefix visits, 7,488 leaves, 10,213 continuation states, 977 scans and 161,211 products.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The package contains 22 modules with 51 named theorem reports. The [kernel replay](kernel.log) checked 117 declarations including 94 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Thalictrum53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent calculation reads the adjacent `2026-12-28-selago53`, `2026-12-28-statice53`, `2026-12-28-myrtle53` and `2026-12-28-swertia53` releases.

The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
