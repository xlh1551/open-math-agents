# Which primes remain available after each outside choice?

For Erdős 1052 at binary odd cost 12 on S = {11,17,19,53,79}, assume `FiveNoFive.Data n S` and ν₂(n) ≥ 17. The [starting theorem](Nerine53Complete.lean) preserves one exclusion set for the entire outside forest while allowing any cutoff L ≤ 58,000 and any certified [filtered table](../2026-12-28-myrtle53/README.md).

## Stepping through the small primes

Write O for the actual outside set. Let W consist of the elements of O below L. The [state](Nerine53State.lean) partitions W into the selected part Y and the pending part X. The available set F lies inside Y and must contain every selected prime dividing p+1 for **any** future p in O. This includes parents above the cutoff.

* [`ner_split`](Nerine53Split.lean) proves that a feasible state can skip the current row or afford to take it. Taking p consumes the listed children and makes p available. A consumed child cannot be required by a different parent.
* [`ner_price`](Nerine53Suffix.lean) proves two necessary price comparisons at every step. The lower bound for the remaining rows allows any affordable selection, dropping the child and exclusion restrictions. The base case uses [the eleven large primes](../2026-12-28-narcissus53/README.md).
* [`ner_tail` and `ner_next`](Nerine53Complete.lean) recover the eleven reserved slots and advance by the least remaining prime. The ratio, budget and available children are preserved for the next step.

The remaining tasks are to certify the executable bounds, the enumeration of continuations and the final decisions for every group. This is a transfer result. The uniform lower bound remains 12.

## Arithmetic comparison at 22,000

The independent run compared exact suffix products with lower bounds rounded down at scale 2^62. Both visited 901,612 states and reached the same 72,030 terminal selections, giving 204,165 pairs of a selection and a compatible exclusion set. At each such selection the check factored the shifts again to reconstruct unused children. It also checked the central ratio, remaining budget and all compatible exclusions. At this cutoff the two calculations agreed exactly. These experimental counts are outside the proof.

Keep the pinned `2026-12-28-mimosa53`, `2026-12-28-myrtle53` and `2026-12-28-narcissus53` directories adjacent to this one even in prebuilt mode.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [independent comparison](check.py) reads the certified tables and the numerical trial log. The replay omits the compiler's partial implementation of `nerSuffix`. The logical definition remains part of the checked environment. No Lean proof depends on Python results.

The [audit](audit.py) checked 15 named theorems against the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The independent [kernel replay](kernel.log) checked 58 declarations including 41 theorem declarations and omitted one compiler-generated partial recursion helper. All theorem declarations were checked.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Narcissus53Complete` and its dependencies on `LEAN_PATH`. The local runs used verified compiled dependencies and repeated the new build and kernel replay from the unpacked archive.
