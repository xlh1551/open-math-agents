# The charge at 11 is at most two at odd cost thirteen

Assume `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n` and `oddCost S (sourceForest n S 2) = 13`. The [main theorem](Succisa53Complete.lean) `sccx_complete` proves

```lean
charge (sourceForest n S 2) 11 ≤ 2
```

[Silene53](../2026-12-28-silene53/README.md) bounded the charge by three. If three were attained, [Stipa53](../2026-12-28-stipa53/README.md) would force the vector (3, 3, 4, 1, 2) at index 58, in the coordinate order 11, 17, 19, 53 and 79. This is high group 79. Its masks exclude 7 and 31 from the outside set, so the restricted catalogue below 22,000 applies.

The [first batch](Succisa53Part00.lean) begins the partition of 203 paths across thirty batches. The proof uses the base-two Fermat filter and five continuation steps, joins the paths and applies the exclusion to the actual vector. The independent arithmetic check counts 284,230 visits, 15,550 leaves, 25,942 continuation states, 3,294 scans and 538,934 products.

The conclusion concerns the charge of the binary forest at 11. It does not bound the exponent of 11 in n by two. The cases of charge zero, one or two remain open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 37 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 73 declarations including 70 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Stipa53Complete` and its dependencies on `LEAN_PATH`. The [independent calculation](check.py) uses pinned files in the adjacent `2026-12-28-selago53` and `2026-12-28-myrtle53` directories in both modes. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
