# Twelve more charge groups excluded at cost 12

For Erdős 1052 assume `FiveNoFive.Data n S`, S = {11,17,19,53,79}, ν₂(n) ≥ 17 and binary odd cost 12. Number the eleven low groups first and then the eleven high groups as in [Mimosa53](../2026-12-28-mimosa53/Mimosa53Data.lean). The low branch has ν₁₁(n) = 2.

[Oleander53Complete](Oleander53Complete.lean) proves `olx_complete`. Under these assumptions the actual vector belongs to one of three low or five high groups. Moreover the same mask family witnesses the implication needed to check any stronger continuation. The uniform cost bound is still 12.

| Branch | Excluded earlier | Excluded here | Remaining |
| --- | --- | --- | --- |
| Low | 1, 3 | 2, 4, 6, 7, 10, 11 | 5, 8, 9 |
| High | — | 14, 15, 16, 18, 20, 22 | 12, 13, 17, 19, 21 |

The [pilot](Oleander53Pilot.lean), [low](Oleander53Low.lean) and [high](Oleander53High.lean) proofs evaluate [Olive53](../2026-12-28-olive53/README.md) in the Lean kernel. The [independent check](check.py) traverses 30,048 nodes and reaches 238 terminal selections for these twelve groups. A denominator bound eliminates 157 and a two-tier price inequality eliminates the other 81. Without cancelling common factors, these tests would miss four. The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340.

## Verification

The [audit](audit.py) checked 15 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 30 declarations including 29 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Olive53Complete` and its dependencies on `LEAN_PATH`. The independent check needs the sibling directories `2026-12-28-mimosa53` and `2026-12-28-myrtle53` in both modes. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
