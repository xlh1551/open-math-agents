# The dyadic index is at least 60 at binary odd cost thirteen

Assume `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n` and `oddCost S (sourceForest n S 2) = 13`. Then [thl_complete](Thalictrum53Complete.lean) gives

```lean
60 ≤ kdnM n S
```

[Tanacetum53](../2026-12-28-tanacetum53/README.md) reduced index 59 to two high vectors, (1, 3, 6, 2, 1) and (1, 7, 2, 1, 2), in order 11, 17, 19, 53, 79. The [unused factor](../2026-12-28-teucrium53/README.md) leaves only five masks to check. The [coverage proof](Thalictrum53Rows.lean) keeps each original mask. All five contain 7 and 31.

The search uses the catalogue below 22,000 and three continuation steps. The mask numbers in the table count from one in the original Selago53 high groups.

| Group | Masks | Visits | Continuation states | Smooth products | Check |
|---|---|---:|---:|---:|---|
| 38 | 2 | 431 | 6 | 0 | Direct |
| 54 | 1, 6 | 3,198 | 10 | 0 | Direct |
| 54 | 5 | 24,095 | 2,983 | 41,207 | 24 paths in four batches |
| 54 | 7 | 42,019 | 3,660 | 32,587 | 26 paths in four batches |

The proof rules out index 59. The feasibility of index 60 and of cost thirteen remains open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 25 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 53 declarations including 44 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Teucrium53Complete` and its dependencies on `LEAN_PATH`. The [independent calculation](check.py) uses pinned files in the adjacent `2026-12-28-selago53` and `2026-12-28-myrtle53` directories in both modes. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
