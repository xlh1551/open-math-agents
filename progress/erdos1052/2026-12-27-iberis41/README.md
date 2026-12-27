# Two subset inequalities for support 41

[The reduction ibs_complete](Iberis41Complete.lean) states that under `FiveNoFive.Data n S`, $S=\{11,17,19,41,79\}$, $\nu_2(n)\ge17$ and binary odd cost at most 13, a finite witness must exist. The witness consists of five nonnegative charges $v$, a free subset $G\subseteq\{7,31,127,8191\}$ and a paid subset $E$ of the 35 listed keys.

[The predicate ibsValid](Iberis41Data.lean) requires a total charge at most 13. For $M=\prod_s s^{v_s}$ and its bit length $m$, it also requires $2^{m+1}<3M$. The charges of $E$ fit within $v$, and both the [outside](Iberis41Outside.lean) and [binary](Iberis41Binary.lean) products must be at most one after normalization. The chosen subsets are shared between the two products.

The companion theorem `ibs_exclude` would give the lower bound 14 once all these witnesses are excluded. The [independent calculation](independent.log) tests the normalizations for every free subset at every cost from zero to 13.

## Verification

The [axiom audit](audit.py) covers 21 named statements. The [separate kernel replay](kernel.log) checks 44 declarations, including 36 theorem declarations. No declarations were omitted. The [final reports](Iberis41Complete.audit.log) use only the standard Lean axioms. The [independent check](check.py) can be run with Python 3.

Run `bash verify.sh` with the pinned sibling packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds prerequisites. With Hydrangea41Complete and its dependencies already on LEAN_PATH, run `PREBUILT=1 bash verify.sh` for this package. Local verification used a compact cache of earlier proofs, a fresh build of these modules and a separate kernel replay. The archive was unpacked and matched to the checked sources and reports.
