# Reducing cost-12 coverage to finite interval checks

The new [transfer theorem](Mimosa53Complete.lean) reduces the first search for Erdős 1052 to checks of integer intervals. Assume `FiveNoFive.Data n S`, S = {11,17,19,53,79}, ν₂(n) ≥ 17 and binary odd cost 12. The low branch is ν₁₁(n) = 2. Once a covering list of intervals has passed, `mmx_complete` supplies a group for the **actual** charge vector and a set in that group disjoint from the entire outside forest.

## What the checker considers

1. The [data](Mimosa53Data.lean) list eight free selections in the low branch and sixteen in the high branch. [`mmx_pick`](Mimosa53Flags.lean) proves these cover the relevant powersets. [`mmx_inputs`](Mimosa53Inputs.lean) proves that the unreduced fractions used by the checker represent both initial prices.
2. For a charge vector (p,q,r,s,t) of total 12, encode its first three entries as 169p + 13q + r. [`mmx_batch`](Mimosa53Start.lean) recovers all five charges. It decodes p, q and r, enumerates s from zero through the remaining budget, and sets t to the balance.
3. At a vector satisfying the ratio condition, [`mmxStart`](Mimosa53Start.lean) runs [the certified paid search](../2026-12-28-meadowsweet53/README.md) for every free selection. Only recorded sets for this branch and vector can justify coverage. If the group is absent, every path must be excluded.

There are 11 groups on each branch, with 66 low and 56 high sets. The required interval decisions are still hypotheses of this theorem. The outside forest must also be ruled out for each listed group. The uniform lower bound remains 12.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [generator](generate.py) reproduces the data module. The independent check reconstructs the factors and inclusion-minimal sets, then compares the full interval enumeration with all 1,820 ordered five-tuples of total 12. The [standalone check](check.py) reads pinned inputs from the adjacent [numerical archive](../2026-12-28-cost12/README.md). No Lean proof depends on Python results.

The [audit](audit.py) checked 13 named theorems against the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The independent [kernel replay](kernel.log) checked 66 declarations including 34 theorem declarations with zero omissions.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Keep the numerical directory alongside this one. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Meadowsweet53Complete` and its dependencies on `LEAN_PATH`. The local runs used verified compiled dependencies and repeated the new build and kernel replay from the unpacked archive.
