# Reusing two checked subtrees in group 8

This package checks part of the low case in [Papaver53](../2026-12-28-papaver53/README.md). The charge vector is (1,3,2,2,4) on {11,17,19,53,79}. Group 8 as a whole remains open, as does high group 13. The common bound on cost remains 12.

The [Lean file](Passiflora53Complete.lean) uses two forms of [subtree reuse](../2026-12-28-pandanus53/README.md). Each key records depth, lower bound, remaining cost, denominator u and numerator v of the ratio v/u, and the ordered list of available children. A lookup is justified only by a theorem for the entire key.

* `psf08_t00030` proves the claim for key 30. The theorem `psf08_t00066` uses it while checking the continuation at key 66.
* `psf08_t00094` proves the claim for key 94. The theorem `psf08_t00095` uses it to discharge a 40-choice prefix path in group 8. Three selections survive the prefix cuts on that path.

The [independent replay](check.py) reconstructs the path from the original rows and checks both continuations with and without the listed results. Each exact key occurs once. The figures count the search below that starting point. Prior checking of the reused key is a separate obligation.

| Task | States before reuse | Products before reuse | States covered by the key | Products covered by the key |
| --- | ---: | ---: | ---: | ---: |
| 66 | 229 | 36,538 | 118 | 18,088 |
| 95 | 403 | 34,583 | 172 | 16,494 |

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checked 4 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 11 declarations including 8 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Papaver53Complete` and its dependencies on `LEAN_PATH`. The independent check in both modes reads files from the sibling directories `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
