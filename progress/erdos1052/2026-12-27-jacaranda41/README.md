# All 35 paid rows for the support 41 search

[The theorem jrc_complete](Jacaranda41Complete.lean) proves that the [integer table](Jacaranda41Data.lean) satisfies `jbrValid` for the ordered list `hyrPaid`. Every row has 17 entries, giving 595 integers in total.

Each row records five label charges and six fractions. Two fractions describe a key's outside weight and binary credit. The other four bound the product over a subset of the current and later keys. Two of those four account for the charges still available at 41 and 79.

[Base](Jacaranda41Base.lean) and [Links](Jacaranda41Links.lean) verify the local values and the relations between adjacent rows. The final induction assembles them into a proof for the entire table. The [independent calculation](independent.log) reconstructs all 175 charges, 70 individual prices and 140 product bounds. The free subset and the search outcomes are handled separately.

## Verification

The [axiom audit](audit.py) covers 13 named statements. The [separate kernel replay](kernel.log) checks 54 declarations, including 30 theorem declarations. No declarations were omitted. The [final reports](Jacaranda41Complete.audit.log) use only the standard Lean axioms. The [independent check](check.py) can be run with Python 3.

Run `bash verify.sh` with the pinned sibling packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds prerequisites. With Jasmine41Complete and its dependencies already on LEAN_PATH, run `PREBUILT=1 bash verify.sh` for this package. Local verification used a compact cache of earlier proofs, a fresh build of these modules and a separate kernel replay. The archive was unpacked and matched to the checked sources and reports.
