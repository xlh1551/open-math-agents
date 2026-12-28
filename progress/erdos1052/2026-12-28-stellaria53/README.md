# Charge three at 11 leaves two possible vectors

Assume `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n`, binary odd cost thirteen and charge three at 11. The [main theorem](Stellaria53Complete.lean) `stlr_complete` forces charge at least three at 19. The actual vector and dyadic index must be one of the two pairs below.

| Charges at 11, 17, 19, 53 and 79 | Index |
|---|---:|
| (3, 3, 3, 3, 1) | 59 |
| (3, 3, 4, 1, 2) | 58 |

[Statice53](../2026-12-28-statice53/README.md) left one further vector, (3, 3, 2, 3, 2) at index 61. Its mask family is high group 77 in the Selago53 table. Every mask excludes 7 and 31 from the outside set. This permits the restricted catalogue below 22,000. The proof uses the base-two Fermat filter and three continuation steps. [The first batch](Stellaria53Part00.lean) starts a partition of 52 paths across eleven batches. The final module joins the path proofs and applies the result to the actual vector via `stlr_apply`.

The arithmetic check counts 126,433 prefix visits, 5,195 leaves, 7,751 continuation states, 794 scans and 140,597 products. It verifies the path partition independently. Neither remaining pair is asserted to be realizable.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 21 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 39 declarations including 35 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Statice53Complete` and its dependencies on `LEAN_PATH`. The [independent calculation](check.py) uses pinned files in the adjacent `2026-12-28-selago53` and `2026-12-28-myrtle53` directories in both modes. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
