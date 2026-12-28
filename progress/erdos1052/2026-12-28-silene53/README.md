# At cost thirteen the charge at 11 is at most three

For `D : FiveNoFive.Data n S` with `17 ≤ padicValNat 2 n` and `oddCost S (sourceForest n S 2) = 13`, the [main proof](Silene53Complete.lean) establishes

```lean
charge (sourceForest n S 2) 11 ≤ 3
```

[Senna53](../2026-12-28-senna53/README.md) had reduced charges four and five to four vectors on the high branch, with 32 possible minimal masks. This proof excludes all four vectors.

## Why nine groups suffice

A mask lists keys excluded from the outside set. Any subset inherits this exclusion. The [coverage proof](Silene53Data.lean) checks that every one of the 32 masks contains a listed subset for the same vector. This gives nine groups. In particular the vector (4, 2, 2, 2, 3) uses six groups. Each group keeps enough common keys to constrain the outside set.

Each case excludes both 7 and 31 from the outside set and has dyadic index at most 66. The [transfer](Silene53Transfer.lean) therefore allows the earlier restricted catalogue and the outside search at cutoff 22,000. The proof checks two continuation steps. The largest group, C, is split into 30 paths checked in five parts, from [part 0](Silene53Part0.lean) through [part 4](Silene53Part4.lean).

The independent arithmetic check counts 73,773 visits, 3,447 leaves, 3,850 continuation states, 114 scans and 14,165 products. It also checks the path split and the coverage of the original masks. Charges zero through three remain to be considered. This leaves the cost-thirteen case open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 33 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 74 declarations including 60 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Senna53Complete` and its dependencies on `LEAN_PATH`. The [independent calculation](check.py) needs the pinned tables in `2026-12-28-myrtle53` and `2026-12-28-selago53` in both modes. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
