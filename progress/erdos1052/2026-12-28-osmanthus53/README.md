# Group 21 excluded by two steps in the prime table

For Erdős 1052 assume `FiveNoFive.Data n S`, S = {11,17,19,53,79}, ν₂(n) ≥ 17 and binary odd cost 12. Theorem [`osx_complete`](Osmanthus53Complete.lean) removes the high-branch charge vector (1,5,3,1,2) from the [eight remaining groups](../2026-12-28-oleander53/README.md). The low branch has ν₁₁(n) = 2. Its groups 5, 8 and 9 remain. The high branch retains groups 12, 13, 17 and 19. The cost bound remains 12.

The [recursive test](Osmanthus53Small.lean) uses [Orris53](../2026-12-28-orris53/README.md) to bound the least remaining prime p. It scans the [catalogue](../2026-12-28-myrtle53/Myrtle53Data.lean) only if the upper bound on p+1 is at most 58,000. The catalogue must contain a row for a genuine p, and every ordinary child in that row must be available. The recursion checks all qualifying rows. At zero remaining depth a nonempty interval alone can never justify rejection.

The [arithmetic replay](check.py) starts with 418 terminal selections. The short tests remove 402, and empty intervals remove another ten. The six scans produce 15 candidates. Only one needs a second scan, which produces two candidates, both rejected. The largest upper bounds on p+1 in the two rounds are 36,617 and 24,989. The theorem `osx_g21` checks the full decision in the Lean kernel.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checked 5 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 20 declarations including 13 theorem declarations and omitted only the compiler-generated partial recursion helper for `osxRun`.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Orris53Complete` and its dependencies on `LEAN_PATH`. The independent check in both modes reads files from the sibling directories `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
