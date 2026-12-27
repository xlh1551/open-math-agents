# Soundness of the integer subset search on support 41

[The theorem jbr_sound](Jasmine41Complete.lean) shows that a feasible completion prevents `jbrRun` from returning true. Thus a true result rejects the state. Each step either excludes the current key or includes it and deducts its five charges. The inclusion step is needed only when the charges fit.

[Pairs](Jasmine41Pairs.lean) represents a rational by integers with a positive denominator. [Rows](Jasmine41Rows.lean) specifies the 17 numbers required at each paid key. [Checks](Jasmine41Checks.lean) proves that the integer comparisons implement the rational lower bounds. The [independent tests](independent.log) compare the search to exhaustive enumeration on 162 small examples.

The conclusion `jbr_complete` still requires a valid table and successful tests for every admissible charge vector and every free subset. With this evidence, it would give the lower bound 14 for support 41 under `FiveNoFive.Data` and $\nu_2(n)\ge17$.

## Verification

The [axiom audit](audit.py) covers 14 named statements. The [separate kernel replay](kernel.log) checks 107 declarations, including 48 theorem declarations. It excludes only the compiler-generated partial implementations `FiveSeedForest.jbrValid._unsafe_rec` and `FiveSeedForest.jbrRun._unsafe_rec`. The [final reports](Jasmine41Complete.audit.log) use only the standard Lean axioms. The [independent check](check.py) can be run with Python 3.

Run `bash verify.sh` with the pinned sibling packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds prerequisites. With Ixia41Complete and its dependencies already on LEAN_PATH, run `PREBUILT=1 bash verify.sh` for this package. Local verification used a compact cache of earlier proofs, a fresh build of these modules and a separate kernel replay. The archive was unpacked and matched to the checked sources and reports.
