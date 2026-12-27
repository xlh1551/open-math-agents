# A common set of 39 terminal keys on support 41

[The theorem hyr_complete](Hydrangea41Complete.lean) uses `FiveNoFive.Data n S` for $S=\{11,17,19,41,79\}$, $\nu_2(n)\ge17$ and binary odd cost at most 13. It produces one subset of 39 possible keys serving both product inequalities. Its charge at each label is bounded by the corresponding charge of the binary forest.

[The list](Hydrangea41Smooth.lean) contains 35 paid terminals and four free ones, $7,31,127,8191$. A paid terminal uses a label from $S$ in its successor. [Paid](Hydrangea41Paid.lean) bounds all the paid terms omitted from the list. [Free](Hydrangea41Free.lean) accounts explicitly for 131071 and 524287, then bounds the remaining loss by $1/805306368$. [Tail](Hydrangea41Tail.lean) combines these estimates.

The [integer check](independent.log) verifies 654 smooth shifts, 185 composite witnesses among 257 paid candidates, and the split of 72 paid primes into 35 selected keys and 37 remaining prices. The two product inequalities still have to be tested on every admissible subset.

## Verification

The [axiom audit](audit.py) covers 23 named statements. The [separate kernel replay](kernel.log) checks 46 declarations, including 37 theorem declarations. No declarations were omitted. The [final reports](Hydrangea41Complete.audit.log) use only the standard Lean axioms. The [independent check](check.py) can be run with Python 3.

Run `bash verify.sh` with the pinned sibling packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds prerequisites. With Hellebore41Complete and its dependencies already on LEAN_PATH, run `PREBUILT=1 bash verify.sh` for this package. Local verification used a compact cache of earlier proofs, a fresh build of these modules and a separate kernel replay. The archive was unpacked and matched to the checked sources and reports.
