# One cost-12 vector remains on each branch

Assume `FiveNoFive.Data n S`, S = {11,17,19,53,79}, ν₂(n) ≥ 17 and binary odd cost 12 in the Erdős 1052 reduction. Theorem [`ppv_complete`](Papaver53Complete.lean) fixes both the charge vector and its family of compatible masks. It transfers a successful search with any continuation on that row to an actual residual state. Group indices start at one across the [low and high tables](../2026-12-28-mimosa53/Mimosa53Data.lean).

| Branch | Remaining group | Vector in support order | Masks |
| --- | ---: | --- | ---: |
| Low, ν₁₁(n) = 2 | 8 | (1,3,2,2,4) | 2 |
| High, ν₁₁(n) ≠ 2 | 13 | (0,4,3,3,2) | 21 |

This leaves two of the 22 groups open. The shared lower bound on cost remains 12.

## How the three proofs fit together

Each decision [splits the search](../2026-12-28-pandanus53/README.md) at selected prefixes. A path records the choices in reverse order, with true for inclusion. The kernel checks batches of paths, then `pnx_join` joins the two proofs at every fork up to the empty path. The proof for each group permits up to six additional primes and uses the necessary base-2 Fermat condition. Any composite passing the filters still requires a continuation.

| Proof | Paths | Selections below 22,000 | Product scans | Candidates after filtering |
| --- | ---: | ---: | ---: | ---: |
| [Group 19](Papaver53G19.lean) | 29 | 2,318 | 155 | 320 |
| [Group 9](Papaver53G09.lean) | 33 | 363 | 248 | 722 |
| [Group 17](Papaver53G17.lean) | 39 | 3,427 | 471 | 1,266 |

The [independent check](check.py) verifies that each set of paths partitions the full binary tree. It separately evaluates the unsplit search using exact fractions and products of subsets and powers. It also checks the unique family of masks for each remaining vector.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checked 22 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 46 declarations including 44 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Pandanus53Complete` and its dependencies on `LEAN_PATH`. The independent check in both modes reads files from the sibling directories `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
