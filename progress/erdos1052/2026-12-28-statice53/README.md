# Charge three at 11 forces charge three at 17

Let `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n` and `oddCost S (sourceForest n S 2) = 13`. Write T for the binary source forest. If the charge at 11 is three, [stx_complete](Statice53Complete.lean) gives

```lean
charge T 17 = 3
```

The stronger statement `stx_last` limits the actual charge vector and dyadic index to the three pairs below. The coordinates correspond to 11, 17, 19, 53 and 79.

| Charge vector | Dyadic index |
|---|---:|
| (3, 3, 2, 3, 2) | 61 |
| (3, 3, 3, 3, 1) | 59 |
| (3, 3, 4, 1, 2) | 58 |

## Two exclusions

[Spiraea53](../2026-12-28-spiraea53/README.md) left five pairs at charge three. The [first exclusion](Statice53First.lean) removes (3, 1, 3, 2, 4). Every relevant mask contains 7 and 31, so the previous restricted catalogue suffices. Four batches cover 30 paths. The independent computation counts 38,415 prefix visits and 1,562 leaves.

For (3, 2, 3, 2, 3), the selected keys exclude 7 from the selection itself. The earlier argument requiring 7 among the selected keys cannot apply. A [catalogue below 22,000](Statice53Data.lean) with 242 rows allows both 7 and 31. [The transfer](Statice53Transfer.lean) and [the finite test](Statice53Run.lean) rule out this vector. The independent computation counts 28,149 prefix visits and 454 leaves.

The three remaining pairs and smaller first charges still need investigation. These are necessary conditions on a hypothetical cost-thirteen forest.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 38 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 84 declarations including 66 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Spiraea53Complete` and its dependencies on `LEAN_PATH`. The [independent check](check.py) uses the pinned files in `2026-12-28-selago53` and `2026-12-28-myrtle53` in both modes. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
