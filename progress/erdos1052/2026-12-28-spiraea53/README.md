# Eight exclusions at cost thirteen

Let `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n` and `oddCost S (sourceForest n S 2) = 13`. The [uniform bound](Spiraea53Complete.lean) is now

```lean
57 ≤ kdnM n S ∧ kdnM n S ≤ 73
```

If the exponent of 11 differs from two, the [lower bound rises to 58](Spiraea53High.lean). The index 57 forces the low vector (1, 7, 3, 1, 1). At 73 the low vector must be (0, 2, 2, 1, 8) and the high vector must be (0, 0, 3, 5, 5). These are necessary conditions for reaching either endpoint.

## Charge three at 11

[Solidago53](../2026-12-28-solidago53/README.md) gives the primary classification. Seven high groups with first charge three and the high vector (2, 5, 4, 0, 2) fail the outside test. Across the eight groups the independent calculation counts 16,346 visits and 63 leaves. Count bounds close 40 leaves and price bounds close 23. [The decisions](Spiraea53Tests.lean) require no further continuation steps.

The [remaining pairs](Spiraea53Complete.lean) at first charge three use coordinates in the order 11, 17, 19, 53, 79.

| Charge vector | Dyadic index |
|---|---:|
| (3, 1, 3, 2, 4) | 64 |
| (3, 2, 3, 2, 3) | 62 |
| (3, 3, 2, 3, 2) | 61 |
| (3, 3, 3, 3, 1) | 59 |
| (3, 3, 4, 1, 2) | 58 |

These five cases and the smaller first charges remain open at this stage.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 25 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 58 declarations including 47 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Solidago53Complete` and its dependencies on `LEAN_PATH`. The [arithmetic check](check.py) needs the pinned tables in the adjacent `2026-12-28-myrtle53` and `2026-12-28-selago53` directories in both modes. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
