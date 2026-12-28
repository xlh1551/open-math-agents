# Every feasible cost-12 selection contains a recorded set

For the support {11,17,19,53,79} in Erdős 1052, the first finite search is now certified. The set retained by the proof belongs to the candidate's own branch and charge vector. **The outside forest still has to be excluded.** The uniform lower bound on odd cost remains 12.

## The two conclusions

* [`mnx_classify`](Monarda53Complete.lean) applies to any numerical assignment satisfying [`mlwValid`](../2026-12-28-mallow53/Mallow53Data.lean). Some set in the corresponding [group](../2026-12-28-mimosa53/Mimosa53Data.lean) is contained in the selected free and paid keys.
* [`mnx_complete`](Monarda53Complete.lean) applies to `FiveNoFive.Data n S` with this support, ν₂(n) ≥ 17 and binary odd cost exactly 12. The low branch has ν₁₁(n) = 2. Some set in the group for the actual vector is **disjoint from the entire outside forest**. This leaves 11 groups per branch for the next proof. There are 66 recorded sets in the low branch and 56 in the high branch.

The coverage conclusion is sufficient because forbidding only a subset of selected keys allows at least as many outside choices. Any exclusion proof for the larger collection of outside choices also applies to the original candidate.

## Finite decisions

The [first module](Monarda53A.lean) begins a chain through [the last decisions](Monarda53K.lean). Each decision uses `decide +kernel` on one integer interval in [the vector enumeration](../2026-12-28-mimosa53/Mimosa53Start.lean). The [assembly](Monarda53Complete.lean) proves coverage of all admissible triples, combines every interval theorem and applies the transfer result. The logical proof needs neither an empirical count of assignments nor a claim that the recorded sets are minimal.

| Branch | Intervals | Charge vectors | Vectors below the ratio cutoff | Free choices per such vector | Surviving assignments in the independent run |
|---|---:|---:|---:|---:|---:|
| Low | 16 | 1,820 | 1,065 | 8 | 165 |
| High | 69 | 1,820 | 1,065 | 16 | 144 |

The [independent enumeration](independent.log) checked the actual interval endpoints, repeated both searches with integer comparisons, and matched the archived lists of surviving assignments exactly. The largest interval required 10,998 splits.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [generator](generate.py) takes a module name as its argument and writes that Lean file to standard output. The verification script compares each regenerated module with its source. The [standalone check](check.py) reads pinned inputs from the adjacent [numerical archive](../2026-12-28-cost12/README.md). No Lean proof depends on Python results.

The [audit](audit.py) checked 91 named theorems against the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The independent [kernel replay](kernel.log) checked 184 declarations including 181 theorem declarations with zero omissions.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Keep the numerical directory alongside this one. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Mimosa53Complete` and its dependencies on `LEAN_PATH`. The local run used verified compiled dependencies. After a fresh build and independent kernel replay, the extracted archive was matched against those sources, module hashes and audit logs. All 12 modules were regenerated and the independent numerical check was repeated.
