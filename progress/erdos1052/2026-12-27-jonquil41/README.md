# All 16 free subsets on support 41

[The table](Jonquil41Data.lean) records the outside and binary factors associated with each subset of $\{7,31,127,8191\}$. The [flag proofs](Jonquil41Flags.lean) check that the list covers every possibility and that each fraction has the stated value.

The product of these two factors also enters three bounds that can be tested before choosing the free subset. [Cuts](Jonquil41Cuts.lean) and [the final comparison](Jonquil41Complete.lean) show that a witness must pass all three. The [independent calculation](independent.log) checks all 32 factors and finds that the full four-element set attains each minimum. The remaining search still considers all 16 choices when these tests pass.

## Verification

The [axiom audit](audit.py) covers 13 named statements. The [separate kernel replay](kernel.log) checks 52 declarations, including 21 theorem declarations. No declarations were omitted. The [final reports](Jonquil41Complete.audit.log) use only the standard Lean axioms. The [independent check](check.py) can be run with Python 3.

Run `bash verify.sh` with the pinned sibling packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds prerequisites. With Jacaranda41Complete and its dependencies already on LEAN_PATH, run `PREBUILT=1 bash verify.sh` for this package. Local verification used a compact cache of earlier proofs, a fresh build of these modules and a separate kernel replay. The archive was unpacked and matched to the checked sources and reports.
