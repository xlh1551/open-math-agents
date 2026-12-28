# Both primary classifications at odd cost thirteen

Assume `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n` and `oddCost S (sourceForest n S 2) = 13`. The support is then {11, 17, 19, 53, 79}. Write h for the five charges in that order. The low branch has exponent two at 11. In the high branch the exponent is divisible by four.

The [uniform classification](Solidago53Complete.lean) proves that the first charge is at most three and the dyadic index lies between 54 and 73 inclusive, or between 57 and 73 in the low branch. The actual vector occurs in its branch table. Some listed mask for that vector is a subset of `lotChosen n S` and disjoint from the outside set.

## Coverage

| Branch | Intervals | Primary assignments | Vectors | Minimal masks |
|---|---:|---:|---:|---:|
| Low | 33 | 3,954 | 53 | 1,045 |
| High | 114 | 3,812 | 89 | 1,313 |

[Selago53](../2026-12-28-selago53/README.md) proves low coverage. For high coverage, [the assembly](Solidago53Blocks.lean) combines 83 interval decisions in modules A through V with 31 previously proved in [Senna53](../2026-12-28-senna53/README.md). Each branch covers all 560 feasible triples, hence all 2,380 vectors before the price tests. [Silene53](../2026-12-28-silene53/README.md) separately excludes four of the high groups, accounting for 32 masks. These counts describe necessary conditions. Realizability and the exclusion of cost thirteen remain open.

## High-branch restrictions

[At least nine keys](Solidago53High.lean) are selected, including at least two of 7, 31 and 127. [At first charge three](Solidago53Three.lean), there are at least twelve, 31 is selected and the index is at most 66.

At first charge three, the only vector that permits 7 to be absent is [the exceptional vector](Solidago53Exception.lean) (3, 2, 3, 2, 3). For this vector 7 must be absent. Its index is 62. The selected keys are precisely the thirteen below together with 8191, 10111 or both.

    31, 37, 43, 67, 127, 151, 157, 211, 271, 607, 631, 967, 3391

The charge inequalities limit possible extras, and the outside inequality rules out adding 7. Omission from a mask alone would be insufficient.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 100 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 206 declarations including 198 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Silene53Complete` and its dependencies on `LEAN_PATH`. Both modes use the pinned files in the adjacent `2026-12-28-selago53` and `2026-12-28-senna53` directories for the [arithmetic check](check.py). Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
