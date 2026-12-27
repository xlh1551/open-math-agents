# When a branch of the support 41 search can be discarded

[The theorem ixb_checks](Ixia41Complete.lean) gives necessary conditions at each step in a search through the 35 paid keys. A state keeps the five remaining charges and two rational products, the outside score and the binary score. A completion must keep both final scores at most one.

[Bounds](Ixia41Bounds.lean) proves that multiplying the smaller of one and each remaining factor gives a lower bound valid for every subset. This works both for the binary score alone and for the product of the two scores. The outside score can only increase. [Cost](Ixia41Cost.lean) also prices the remaining charges at 41 and 79 at rates of 45 and 40 parts per million respectively. Those bounds can discard a branch whose remaining budget cannot pay for enough of the useful keys.

The theorem `ixb_complete` turns exclusion of all initial states into a lower bound of 14 on the odd cost under `FiveNoFive.Data n S`, $S=\{11,17,19,41,79\}$ and $\nu_2(n)\ge17$. Excluding those states remains a hypothesis of this result.

## Verification

The [axiom audit](audit.py) covers 18 named statements. The [separate kernel replay](kernel.log) checks 34 declarations, including 25 theorem declarations. No declarations were omitted. The [final reports](Ixia41Complete.audit.log) use only the standard Lean axioms. The [independent check](check.py) can be run with Python 3.

Run `bash verify.sh` with the pinned sibling packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds prerequisites. With Iberis41Complete and its dependencies already on LEAN_PATH, run `PREBUILT=1 bash verify.sh` for this package. Local verification used a compact cache of earlier proofs, a fresh build of these modules and a separate kernel replay. The archive was unpacked and matched to the checked sources and reports.
