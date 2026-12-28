# The binary source forest cannot have odd cost 12

[Theorem scl_complete](Scilla53Complete.lean) states that whenever `D : FiveNoFive.Data n S` and ν₂(n) ≥ 17,

    oddCost S (sourceForest n S 2) ≠ 12.

The result covers both possible supports. On support 41 the earlier lower bound `kyr_complete` suffices. On support 53 the last group of the finite search is now closed.

## The last two starting states

The [previous reduction](../2026-12-28-scabiosa53/README.md) shows that a counterexample would have to follow the path of task 2084. That path has just two starting states. The proof checks 286 new keys and reuses key 1916 from [Petunia](../2026-12-28-petunia53/README.md). The direct and split traversals agree on 16,353 search states and 2,131 interval scans.

The path theorem `scl_path` applies the last exclusion directly. A second proof, `scl_root`, uses 53 joins to obtain [task 4026](Scilla53Root.lean), which certifies the empty path. This proof needs only the reduction `pst_pending` and that root certificate for the support-53 case.

## Complete group 13 coverage

The [independent check](check.py) reads the prerequisite certificates and the 340 new decisions. It verifies that all 4,027 task IDs occur exactly once in a tree with 720 keys, 1,654 path leaves and 1,653 joins. Each dependency has a smaller index, every join uses its two children in the prescribed order, and every task other than the root has exactly one parent. See the [arithmetic log](independent.log).

Combining the exclusion with the earlier lower bound of 12 in `FiveSeedForest.edw_complete` gives a lower bound of 13 under the same hypotheses. This package proves the exclusion. The dyadic upper bound and Erdős 1052 remain open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 343 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 917 declarations including 631 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Scabiosa53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-perilla53`, `2026-12-28-petunia53`, `2026-12-28-phlox53`, `2026-12-28-poppy53`, `2026-12-28-protea53`, `2026-12-28-pyrethrum53`, `2026-12-28-quince53`, `2026-12-28-ranunculus53`, `2026-12-28-robinia53`, `2026-12-28-rosa53`, `2026-12-28-rosemary53`, `2026-12-28-salvia53`, `2026-12-28-sanguinaria53`, `2026-12-28-santolina53`, `2026-12-28-saxifrage53`, `2026-12-28-scabiosa53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
