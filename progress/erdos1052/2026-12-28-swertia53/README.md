# Positive charge at 79 for binary odd cost thirteen

Assume `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n` and `oddCost S (sourceForest n S 2) = 13`. Then [swx_complete](Swertia53Complete.lean) proves

```lean
1 ≤ charge (sourceForest n S 2) 79
```

This bounds a charge in the binary source forest. Cost thirteen remains open.

[Succisa53](../2026-12-28-succisa53/README.md) bounds the charge at 11 by two. Filtering the primary classification at that bound leaves seven groups with zero charge at 79. The [rows](Swertia53Rows.lean) are L39, H20, H24, H37, H49, H51 and H66. The low branch L has exponent two at 11 and the high branch H covers the other exponents.

The [transfer](Swertia53Transfer.lean) uses the original mask to certify selected keys. It also excludes 31 from the outside set on the low branch since the definition already removes it. This extra exclusion gives no information about whether 31 is selected. The search checks all 31 masks using the catalogue below 22,000 with three continuation steps and the plain filter.

The independent check counts 25,788 visits, 590 leaves, 734 continuation states, 33 scans and 4,442 smooth products.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 20 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 52 declarations including 39 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Succisa53Complete` and its dependencies on `LEAN_PATH`. The [independent calculation](check.py) uses pinned files in the adjacent `2026-12-28-selago53` and `2026-12-28-statice53` directories in both modes. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
