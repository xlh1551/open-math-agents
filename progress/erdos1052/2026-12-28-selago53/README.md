# The low branch at odd cost thirteen

Let `D : FiveNoFive.Data n S` with `17 ≤ padicValNat 2 n` and `oddCost S (sourceForest n S 2) = 13`. [Seed53](../2026-12-28-seed53/README.md) forces support 53 and restricts the exponent of 11 to two or a multiple of four.

Here the exponent of 11 is **two**. The [main proof](Selago53Complete.lean) establishes two necessary conditions.

* `sgo_complete` gives `57 ≤ kdnM n S ≤ 73`. The actual charge vector occurs among the 53 low groups. One mask listed in that group is contained in `lotChosen n S` and disjoint from `kdnOutside n S true`.
* `sgo_anchor` gives at least eight members of `lotChosen n S`. It contains 7 or it contains both 67 and 157.

A mask lists keys that must stay out of the outside set. A missing key gives no membership information. Neither result settles whether equality at thirteen can occur.

## From the table to the proof

The [low table](Selago53Low.lean) stores 1,045 inclusion-minimal masks. [The transfer](Selago53Table.lean) uses the same lookup function throughout the proof. Seven decision modules, [A](Selago53A.lean) through [G](Selago53G.lean), check 33 inclusive intervals of indices 196p + 14q + r. The final module checks coverage for all 560 feasible triples and combines the decisions using Seed53. This accounts for 2,380 vectors before the initial inequalities.

The [independent check](check.py) recomputes the primary inequalities from literal prices. It finds 3,954 assignments on the low branch. It also checks the [high table](Selago53High.lean) against 3,812 assignments, yielding 1,313 minimal masks in 89 groups. The high branch still needs interval proofs before the table can classify actual high-branch forests.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 43 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 231 declarations including 84 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Seed53Complete` and its dependencies on `LEAN_PATH`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
