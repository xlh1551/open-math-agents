# An executable coverage test for odd cost 12

[The soundness theorem](Matthiola53Complete.lean) proves that when `mttRun` returns true on a feasible state with certified inputs, some recorded set belongs to the supplied list and is contained in the original selection. A true result can certify a pruned subtree or coverage of every remaining possibility. A viable leaf with no match makes the test fail.

The [rows](Matthiola53Rows.lean) record each key, five charges, two price factors and two lower bounds for the remaining list. All fractions have positive denominators. The [checks](Matthiola53Checks.lean) implement the three [Marigold inequalities](../2026-12-28-marigold53/README.md) by integer multiplication. When none excludes a node, the checker visits its skip branch and its take branch if affordable. At a leaf it checks both final prices, exact spending at 11 in the low case, and containment in the selected list.

For Erdős 1052 assume `FiveNoFive.Data n S`, S = {11,17,19,53,79}, ν₂(n) ≥ 17 and odd cost exactly 12. The low branch has ν₁₁(n) = 2. Under the table and root-test hypotheses, [`mtt_complete`](Matthiola53Complete.lean) supplies a recorded set for the same branch and vector, disjoint from the entire outside forest. Certifying these hypotheses for all concrete inputs and ruling out the outside forests remain separate tasks. The uniform lower bound remains 12.

## Independent enumeration

The exact integer walk visits all 1,820 vectors per branch. Of these, 1,065 meet the ratio test. Each gives eight low or sixteen high starting states. The two lists of surviving assignments agree exactly with the archived records.

| Branch | Splits | Leaves failing prices | Leaves failing exact payment | Surviving assignments | Minimal sets |
|---|---:|---:|---:|---:|---:|
| Low | 142,272 | 21 | 17 | 165 | 66 |
| High | 615,522 | 12 | 0 | 144 | 56 |

Each retained set has a surviving assignment covered by no other retained set for that branch and vector. These counts describe the [numerical run](independent.log). The Lean soundness theorem does not assume them.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The replay excludes only the compiler’s partial implementations of `mttValid` and `mttRun`. Their logical definitions and all the proofs were replayed. The [standalone check](check.py) reads pinned inputs from the adjacent [numerical archive](../2026-12-28-cost12/README.md). No Lean proof depends on Python results.

The [audit](audit.py) checked 8 named theorems against the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The independent [kernel replay](kernel.log) checked 96 declarations including 40 theorem declarations and omitted 2 compiler-generated partial recursion helpers. All theorem declarations were checked.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Keep the numerical directory alongside this one. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Marigold53Complete` and its dependencies on `LEAN_PATH`. The local runs used verified compiled dependencies and repeated the new build and kernel replay from the unpacked archive.
