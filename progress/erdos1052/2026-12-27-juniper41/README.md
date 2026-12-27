# From charge vectors to a bounded search on support 41

[The theorem jnp_complete](Juniper41Complete.lean) reduces the odd cost bound of 14 to a list of passing batch tests and a proof that their ranges cover every allowed pair of first coordinates. The hypotheses are `FiveNoFive.Data n S`, $S=\{11,17,19,41,79\}$ and $\nu_2(n)\ge17$.

[Rates](Juniper41Rates.lean) and [Inputs](Juniper41Inputs.lean) convert the two starting scores to exact integer comparisons. [Start](Juniper41Start.lean) rejects a charge vector if its ratio or any common product bound excludes it. Otherwise it tests all 16 free subsets using the 35 paid rows. Each batch fixes the charge of 11 and an inclusive range of charges of 17. The last three coordinates range over all nonnegative triples that keep the total at most 13.

The [arithmetic check](independent.log) evaluates the preliminary comparisons on all 8,568 vectors. The Lean batch results themselves are the remaining hypotheses of the reduction.

## Verification

The [axiom audit](audit.py) covers 13 named statements. The [separate kernel replay](kernel.log) checks 41 declarations, including 29 theorem declarations. It excludes only the compiler-generated partial implementation `FiveSeedForest.jnpTo._unsafe_rec`. The [final reports](Juniper41Complete.audit.log) use only the standard Lean axioms. The [independent check](check.py) can be run with Python 3.

Run `bash verify.sh` with the pinned sibling packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds prerequisites. With Jonquil41Complete and its dependencies already on LEAN_PATH, run `PREBUILT=1 bash verify.sh` for this package. Local verification used a compact cache of earlier proofs, a fresh build of these modules and a separate kernel replay. The archive was unpacked and matched to the checked sources and reports.
