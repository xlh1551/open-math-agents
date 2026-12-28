# A uniform lower bound of thirteen for the binary source forest

Let `D : FiveNoFive.Data n S` and assume `17 ≤ padicValNat 2 n`. The [main theorem](Seed53Complete.lean) `FiveSeedForest.scl_thirteen` gives

```lean
13 ≤ oddCost S (sourceForest n S 2)
```

The earlier bound `edw_complete` gives at least twelve. [Scilla53](../2026-12-28-scilla53/README.md) rules out equality at twelve for both supports. At thirteen, `scl_equality` restricts the support to `crlLabels 53` (11, 17, 19, 53 and 79). The exponent of 11 in n is either two or divisible by four.

## What remains at equality

The [reserve estimate](Seed53Reserve.lean) shows that a cost at most fourteen gives `kdnM n S ≤ 88`. Under the large valuation and support 53 hypotheses, eleven outside primes can be selected at or above 786432, ten of them at or above 2^39. Their product of ratios q/(q+1) is at least 1 − 11/2^23. The [arithmetic check](check.py) verifies this margin and the size of the enumeration independently.

The [transfer theorem](Seed53Transfer.lean) `sdq_complete` reduces a classification at cost thirteen to interval coverage and Boolean tests for a supplied table of masks. The first three charges p, q and r use the index 196p + 14q + r. There are 560 feasible triples and 2380 five-coordinate vectors. If both obligations hold for the relevant branch, some listed mask for the actual vector is contained in `lotChosen n S` and disjoint from `kdnOutside n S b`.

The table and its test proofs remain to be supplied. This result leaves equality at thirteen and Erdős problem 1052 open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 12 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 42 declarations including 37 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Scilla53Complete`, `EdraianthusComplete` and their dependencies on `LEAN_PATH`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
